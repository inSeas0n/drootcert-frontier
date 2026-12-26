import DroOtCert
theorem neg_17_classical (P : Prop) : P ∨ ¬ P := Classical.em P
/-- info: 'neg_17_classical' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms neg_17_classical
