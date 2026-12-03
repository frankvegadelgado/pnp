import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path
import verify_analytic_bound as v

class ExactIntervalTests(unittest.TestCase):
    def encloses(self, interval, q):
        self.assertLessEqual(Q(interval[0], v.S), q)
        self.assertGreaterEqual(Q(interval[1], v.S), q)

    def test_signed_arithmetic_enclosures(self):
        samples=[Q(-7,3),Q(-1,7),Q(0),Q(2,13),Q(11,3)]
        for x in samples:
            for y in samples:
                self.encloses(v.add(v.scalar(x),v.scalar(y)),x+y)
                self.encloses(v.sub(v.scalar(x),v.scalar(y)),x-y)
                self.encloses(v.mul(v.scalar(x),v.scalar(y)),x*y)
                if y>0:
                    self.encloses(v.div(v.scalar(x),v.scalar(y)),x/y)

    def test_sqrt_enclosures(self):
        for x in [Q(0),Q(1,10),Q(2),Q(17,3)]:
            lo,hi=v.sqrt(v.scalar(x))
            self.assertLessEqual(Q(lo,v.S)**2,x)
            self.assertGreaterEqual(Q(hi,v.S)**2,x)

    def test_asin_half_and_oddness(self):
        # asin(1/2)=pi/6, and both independently evaluated enclosures overlap.
        actual=v.asin_point(v.S//2)
        expected=v.div(v.PI,v.scalar(6))
        self.assertLessEqual(actual[0],expected[1])
        self.assertGreaterEqual(actual[1],expected[0])
        self.assertEqual(v.asin_point(-v.S//2),v.neg(actual))

    def test_complete_cover(self):
        result=v.verify()
        self.assertEqual(result['accepted_boxes'],8)
        self.assertGreater(result['minimum_accepted_lower_bound_scaled'],0)

    def test_rejects_false_ratio(self):
        p=subprocess.run([sys.executable,str(Path(v.__file__)), '--rho','909/1000'],
                         text=True,capture_output=True)
        self.assertNotEqual(p.returncode,0)
        self.assertIn('REFUTED',p.stderr)

if __name__=='__main__':
    unittest.main()
