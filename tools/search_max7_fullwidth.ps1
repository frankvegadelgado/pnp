# Exhaustive score-profile search for independent full-width MAX-7SAT gadgets.
# There are four local padding variables, hence 16 completions of each source
# triple. This enumerates every profile through ten clauses.

$maxClauses = 10
$profiles = @()
for ($clauses = 1; $clauses -le $maxClauses; $clauses++) {
  for ($rNae = 0; $rNae -le $clauses; $rNae++) {
    for ($rConstant = $rNae + 1; $rConstant -le $clauses; $rConstant++) {
      if ((32 * $rConstant + 96 * $rNae) -le $clauses) {
        $profiles += [PSCustomObject]@{
          Clauses = $clauses
          RConstant = $rConstant
          RNae = $rNae
          Baseline = $clauses - $rConstant
          Bonus = $rConstant - $rNae
        }
      }
    }
  }
}

Write-Output "independent full-width exact-MAX-7SAT profile search through $maxClauses clauses"
Write-Output "required A/B < 79956/10000 (7.9956)"
if ($profiles.Count -eq 0) {
  Write-Output "No distinguishing profile exists: at least 32 clauses are required."
  exit 0
}
$profiles | Format-Table -AutoSize | Out-String | Write-Output
