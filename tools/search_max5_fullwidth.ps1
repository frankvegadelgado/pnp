# Exhaustive profile search for full-width exact MAX-5SAT NAE gadgets.
#
# A five-literal clause on x,y,z,a,b is false on one of the 32 local
# assignments. Thus a clause multiset is exactly its vector of falsification
# counts. The loops below enumerate every feasible score profile through ten
# clauses; they are not a random sample of gadgets.

$maxClauses = 10
$requiredNumerator = 14364
$requiredDenominator = 10000
$profiles = @()

for ($clauses = 1; $clauses -le $maxClauses; $clauses++) {
  for ($rNae = 0; $rNae -le $clauses; $rNae++) {
    for ($rConstant = $rNae + 1; $rConstant -le $clauses; $rConstant++) {
      $needed = 8 * $rConstant + 24 * $rNae
      if ($needed -le $clauses) {
        $baseline = $clauses - $rConstant
        $bonus = $rConstant - $rNae
        $profiles += [PSCustomObject]@{
          Clauses = $clauses
          RConstant = $rConstant
          RNae = $rNae
          Baseline = $baseline
          Bonus = $bonus
        }
      }
    }
  }
}

Write-Output "full-width exact-MAX-5SAT profile search through $maxClauses clauses"
Write-Output "required A/B < 14364/10000 (1.4364)"
if ($profiles.Count -eq 0) {
  Write-Output "No distinguishing profile exists."
  exit 0
}

$best = $profiles | Sort-Object @{ Expression = { $_.Baseline / $_.Bonus } }, Clauses | Select-Object -First 1
$crosses = (10000 * $best.Baseline) -lt (14364 * $best.Bonus)
Write-Output ("best feasible profile: clauses={0}, r_constant={1}, r_nae={2}, A={3}, B={4}, A/B={5}/{6} ({7:N4})" -f $best.Clauses, $best.RConstant, $best.RNae, $best.Baseline, $best.Bonus, $best.Baseline, $best.Bonus, ($best.Baseline / $best.Bonus))
Write-Output "crosses required bound: $crosses"
Write-Output "all feasible profiles:"
$profiles | Format-Table -AutoSize | Out-String | Write-Output
