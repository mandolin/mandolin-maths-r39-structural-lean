module
public import R39P56Singleton
public import R39TenDouble
@[expose] public section

namespace R39P6Low
open R39P56Singleton R39TenDouble R39P56RootEntry R39P56Root R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_low_end_q2_edgecount_eq
    (u v c : V)
    (hne : u≠v) (hab : ¬R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hpos : ∀ x∈resid R u v, 1≤(tag R (left R u c) x).card)
    (hq : (qSet R u v c).card=2)
    (hB : (singleLayer R u).card≤3)
    (d3 E : ℕ)
    (hmargin : E+((singleLayer R u).filter (R v)).card=d3+1)
    (hm : edgeCount R (resid R u v)=37+E)
    (D : ℕ) (hD : D=edgeCount R (resid R u v)-28) (hDcap : D≤10) :
    edgeCount R (resid R u v)=38 ∧ D=10 ∧ E=1 ∧
    (singleLayer R u).card=3 ∧ ((singleLayer R u).filter (R v)).card=0 := by
  have hq' := actual_q_eq_layer R u v c hne hab sym irr hUC hVC uniq hpos
  omega

theorem actual_low_end_q2_T_forbids_wrong_missing
    (m D d1 d3 q b : ℕ)
    (hq : q=2) (hb : b=1+d1+q) (hb3 : b≤3)
    (hm : m+d1=38+d3) (hD : D=m-28)
    (ht_support_forbids : D≤9) : False := by omega

#print axioms actual_low_end_q2_edgecount_eq
#print axioms actual_low_end_q2_T_forbids_wrong_missing
end R39P6Low
