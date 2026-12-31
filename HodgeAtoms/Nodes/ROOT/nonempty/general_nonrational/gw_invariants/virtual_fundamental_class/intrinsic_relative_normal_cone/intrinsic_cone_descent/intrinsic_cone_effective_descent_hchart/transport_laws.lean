module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Tactic.CategoryTheory.Reassoc

public section

open CategoryTheory Limits

namespace HodgeAtoms.IntrinsicConeDescent

/-! ### Laws descend along a faithful functor `Φ : Q ⥤ M`

`D, Q` lie over `E`, `M` over `E'`. -/

section Laws
universe v u
variable {R : Type*} [MonoidWithZero R]
  {D Q M E E' : Type*} [Category D] [Category Q] [Category M] [Category E] [Category E']
  {Ψ : D ⥤ Q} {Φ : Q ⥤ M} {Θ : D ⥤ M} (σ : Ψ ⋙ Φ ≅ Θ)
  {mD : R → D ⥤ D} {mQ : R → Q ⥤ Q} {mM : R → M ⥤ M}
  (α : ∀ s z, Θ.obj ((mD s).obj z) ⟶ (mM s).obj (Θ.obj z)) (β : ∀ s, mQ s ⋙ Φ ≅ Φ ⋙ mM s)
  (γ : ∀ s, mD s ⋙ Ψ ≅ Ψ ⋙ mQ s)
  (key : ∀ s z, Φ.map ((γ s).hom.app z) ≫ (β s).hom.app (Ψ.obj z) ≫ (mM s).map (σ.hom.app z) =
    σ.hom.app ((mD s).obj z) ≫ α s z)

include key in
/-- The unit law of the comparisons `γ` follows from those of `α` and `β` along a faithful `Φ`. -/
theorem descend_unit [Φ.Faithful] (uD : 𝟭 D ≅ mD 1) (uQ : 𝟭 Q ≅ mQ 1) (uM : 𝟭 M ≅ mM 1)
    (hα : ∀ z, Θ.map (uD.hom.app z) ≫ α 1 z = uM.hom.app (Θ.obj z))
    (hβ : ∀ q, Φ.map (uQ.hom.app q) ≫ (β 1).hom.app q = uM.hom.app (Φ.obj q)) (z : D) :
    Ψ.map (uD.hom.app z) ≫ (γ 1).hom.app z = uQ.hom.app (Ψ.obj z) := by
  apply Φ.map_injective
  have n1 : Φ.map (Ψ.map (uD.hom.app z)) ≫ σ.hom.app ((mD 1).obj z) =
      σ.hom.app z ≫ Θ.map (uD.hom.app z) := σ.hom.naturality (uD.hom.app z)
  have n2 : σ.hom.app z ≫ uM.hom.app (Θ.obj z) =
      uM.hom.app (Φ.obj (Ψ.obj z)) ≫ (mM 1).map (σ.hom.app z) := uM.hom.naturality (σ.hom.app z)
  rw [← cancel_mono ((β 1).hom.app (Ψ.obj z)), ← cancel_mono ((mM 1).map (σ.hom.app z))]
  rw [hβ (Ψ.obj z), Functor.map_comp]
  simp only [Category.assoc]
  erw [key 1 z, reassoc_of% n1, hα z]
  exact n2

include key in
/-- The multiplication law of the comparisons `γ` descends along a faithful `Φ`. -/
theorem descend_assoc [Φ.Faithful] (s t : R)
    (aD : mD (s * t) ≅ mD t ⋙ mD s) (aQ : mQ (s * t) ≅ mQ t ⋙ mQ s) (aM : mM (s * t) ≅ mM t ⋙ mM s)
    (hα : ∀ z, α (s * t) z ≫ aM.hom.app (Θ.obj z) =
      Θ.map (aD.hom.app z) ≫ α s ((mD t).obj z) ≫ (mM s).map (α t z))
    (hβ : ∀ q, (β (s * t)).hom.app q ≫ aM.hom.app (Φ.obj q) =
      Φ.map (aQ.hom.app q) ≫ (β s).hom.app ((mQ t).obj q) ≫ (mM s).map ((β t).hom.app q)) (z : D) :
    (γ (s * t)).hom.app z ≫ aQ.hom.app (Ψ.obj z) =
      Ψ.map (aD.hom.app z) ≫ (γ s).hom.app ((mD t).obj z) ≫ (mQ s).map ((γ t).hom.app z) := by
  apply Φ.map_injective
  have n1 : Φ.map (Ψ.map (aD.hom.app z)) ≫ σ.hom.app ((mD s).obj ((mD t).obj z)) =
      σ.hom.app ((mD (s * t)).obj z) ≫ Θ.map (aD.hom.app z) := σ.hom.naturality (aD.hom.app z)
  have n2 : (mM (s * t)).map (σ.hom.app z) ≫ aM.hom.app (Θ.obj z) =
      aM.hom.app (Φ.obj (Ψ.obj z)) ≫ (mM s).map ((mM t).map (σ.hom.app z)) :=
    aM.hom.naturality (σ.hom.app z)
  have n3 : Φ.map ((mQ s).map ((γ t).hom.app z)) ≫ (β s).hom.app ((mQ t).obj (Ψ.obj z)) =
      (β s).hom.app (Ψ.obj ((mD t).obj z)) ≫ (mM s).map (Φ.map ((γ t).hom.app z)) :=
    (β s).hom.naturality ((γ t).hom.app z)
  have k1 := congrArg (mM s).map (key t z)
  simp only [Functor.map_comp] at k1
  rw [← cancel_mono ((β s).hom.app ((mQ t).obj (Ψ.obj z))),
    ← cancel_mono ((mM s).map ((β t).hom.app (Ψ.obj z))),
    ← cancel_mono ((mM s).map ((mM t).map (σ.hom.app z)))]
  simp only [Functor.map_comp, Category.assoc]
  have L : Φ.map ((γ (s * t)).hom.app z) ≫ Φ.map (aQ.hom.app (Ψ.obj z)) ≫
      (β s).hom.app ((mQ t).obj (Ψ.obj z)) ≫ (mM s).map ((β t).hom.app (Ψ.obj z)) ≫
        (mM s).map ((mM t).map (σ.hom.app z)) =
      σ.hom.app ((mD (s * t)).obj z) ≫ α (s * t) z ≫ aM.hom.app (Θ.obj z) := by
    have h := hβ (Ψ.obj z)
    erw [← reassoc_of% h, ← n2, reassoc_of% (key (s * t) z)]
  have Rr : Φ.map (Ψ.map (aD.hom.app z)) ≫ Φ.map ((γ s).hom.app ((mD t).obj z)) ≫
      Φ.map ((mQ s).map ((γ t).hom.app z)) ≫
      (β s).hom.app ((mQ t).obj (Ψ.obj z)) ≫ (mM s).map ((β t).hom.app (Ψ.obj z)) ≫
        (mM s).map ((mM t).map (σ.hom.app z)) =
      σ.hom.app ((mD (s * t)).obj z) ≫ Θ.map (aD.hom.app z) ≫
        α s ((mD t).obj z) ≫ (mM s).map (α t z) := by
    erw [reassoc_of% n3, k1, reassoc_of% (key s ((mD t).obj z)), reassoc_of% n1]
  exact L.trans ((congrArg _ (hα z)).trans Rr.symm)

include key in
/-- The value-at-zero law of the comparisons `γ` descends along a faithful `Φ`. -/
theorem descend_zero [Φ.Faithful]
    {pD : D ⥤ E} {pQ : Q ⥤ E} {pM : M ⥤ E'} {t : E ⥤ E'}
    {eD : E ⥤ D} {eQ : E ⥤ Q} {eM : E' ⥤ M}
    (zD : mD 0 ≅ pD ⋙ eD) (zQ : mQ 0 ≅ pQ ⋙ eQ) (zM : mM 0 ≅ pM ⋙ eM)
    (oΨ : Ψ ⋙ pQ ≅ pD) (oΦ : Φ ⋙ pM ≅ pQ ⋙ t) (oΘ : Θ ⋙ pM ≅ pD ⋙ t)
    (ζΨ : eD ⋙ Ψ ≅ eQ) (ζΦ : eQ ⋙ Φ ≅ t ⋙ eM) (ζΘ : eD ⋙ Θ ≅ t ⋙ eM)
    (keyO : ∀ z, oΦ.hom.app (Ψ.obj z) ≫ t.map (oΨ.hom.app z) = pM.map (σ.hom.app z) ≫ oΘ.hom.app z)
    (keyZ : ∀ x, Φ.map (ζΨ.hom.app x) ≫ ζΦ.hom.app x = σ.hom.app (eD.obj x) ≫ ζΘ.hom.app x)
    (hα : ∀ z, Θ.map (zD.hom.app z) ≫ ζΘ.hom.app (pD.obj z) =
      α 0 z ≫ zM.hom.app (Θ.obj z) ≫ eM.map (oΘ.hom.app z))
    (hβ : ∀ q, Φ.map (zQ.hom.app q) ≫ ζΦ.hom.app (pQ.obj q) =
      (β 0).hom.app q ≫ zM.hom.app (Φ.obj q) ≫ eM.map (oΦ.hom.app q)) (z : D) :
    Ψ.map (zD.hom.app z) ≫ ζΨ.hom.app (pD.obj z) =
      (γ 0).hom.app z ≫ zQ.hom.app (Ψ.obj z) ≫ eQ.map (oΨ.hom.app z) := by
  apply Φ.map_injective
  have n1 : Φ.map (Ψ.map (zD.hom.app z)) ≫ σ.hom.app (eD.obj (pD.obj z)) =
      σ.hom.app ((mD 0).obj z) ≫ Θ.map (zD.hom.app z) := σ.hom.naturality (zD.hom.app z)
  have n2 : Φ.map (eQ.map (oΨ.hom.app z)) ≫ ζΦ.hom.app (pD.obj z) =
      ζΦ.hom.app (pQ.obj (Ψ.obj z)) ≫ eM.map (t.map (oΨ.hom.app z)) :=
    ζΦ.hom.naturality (oΨ.hom.app z)
  have n3 : (mM 0).map (σ.hom.app z) ≫ zM.hom.app (Θ.obj z) =
      zM.hom.app (Φ.obj (Ψ.obj z)) ≫ eM.map (pM.map (σ.hom.app z)) := zM.hom.naturality (σ.hom.app z)
  have k1 := congrArg eM.map (keyO z)
  simp only [Functor.map_comp] at k1
  rw [← cancel_mono (ζΦ.hom.app (pD.obj z))]
  simp only [Functor.map_comp, Category.assoc]
  have L : Φ.map (Ψ.map (zD.hom.app z)) ≫ Φ.map (ζΨ.hom.app (pD.obj z)) ≫ ζΦ.hom.app (pD.obj z) =
      σ.hom.app ((mD 0).obj z) ≫ α 0 z ≫ zM.hom.app (Θ.obj z) ≫ eM.map (oΘ.hom.app z) := by
    erw [keyZ, reassoc_of% n1, hα z]
  have Rr : Φ.map ((γ 0).hom.app z) ≫ Φ.map (zQ.hom.app (Ψ.obj z)) ≫
      Φ.map (eQ.map (oΨ.hom.app z)) ≫ ζΦ.hom.app (pD.obj z) =
      σ.hom.app ((mD 0).obj z) ≫ α 0 z ≫ zM.hom.app (Θ.obj z) ≫ eM.map (oΘ.hom.app z) := by
    erw [n2, reassoc_of% (hβ (Ψ.obj z)), k1, ← reassoc_of% n3, reassoc_of% (key 0 z)]
  exact L.trans Rr.symm
end Laws

/-- Restriction law: primed data over `T'`, unprimed over `T`, `r_` the restriction functors. -/
theorem descend_restrict
    {D Q M D' Q' M' : Type*} [Category D] [Category Q] [Category M]
    [Category D'] [Category Q'] [Category M']
    {Ψ : D ⥤ Q} {Φ : Q ⥤ M} {Θ : D ⥤ M} (σ : Ψ ⋙ Φ ≅ Θ)
    {Ψ' : D' ⥤ Q'} {Φ' : Q' ⥤ M'} {Θ' : D' ⥤ M'} (σ' : Ψ' ⋙ Φ' ≅ Θ') [Φ'.Faithful]
    {rD : D ⥤ D'} {rQ : Q ⥤ Q'} {rM : M ⥤ M'}
    (nΨ : rD ⋙ Ψ' ≅ Ψ ⋙ rQ) (nΦ : rQ ⋙ Φ' ≅ Φ ⋙ rM) (nΘ : rD ⋙ Θ' ≅ Θ ⋙ rM)
    (hσ : ∀ z, Φ'.map (nΨ.hom.app z) ≫ nΦ.hom.app (Ψ.obj z) ≫ rM.map (σ.hom.app z) =
      σ'.hom.app (rD.obj z) ≫ nΘ.hom.app z)
    {mD : D ⥤ D} {mQ : Q ⥤ Q} {mM : M ⥤ M} {mD' : D' ⥤ D'} {mQ' : Q' ⥤ Q'} {mM' : M' ⥤ M'}
    (α : ∀ z, Θ.obj (mD.obj z) ⟶ mM.obj (Θ.obj z)) (β : mQ ⋙ Φ ≅ Φ ⋙ mM) (γ : mD ⋙ Ψ ≅ Ψ ⋙ mQ)
    (α' : ∀ z, Θ'.obj (mD'.obj z) ⟶ mM'.obj (Θ'.obj z)) (β' : mQ' ⋙ Φ' ≅ Φ' ⋙ mM') (γ' : mD' ⋙ Ψ' ≅ Ψ' ⋙ mQ')
    (key : ∀ z, Φ.map (γ.hom.app z) ≫ β.hom.app (Ψ.obj z) ≫ mM.map (σ.hom.app z) =
      σ.hom.app (mD.obj z) ≫ α z)
    (key' : ∀ z, Φ'.map (γ'.hom.app z) ≫ β'.hom.app (Ψ'.obj z) ≫ mM'.map (σ'.hom.app z) =
      σ'.hom.app (mD'.obj z) ≫ α' z)
    (cD : ∀ z, mD'.obj (rD.obj z) ⟶ rD.obj (mD.obj z)) (cQ : ∀ q, mQ'.obj (rQ.obj q) ⟶ rQ.obj (mQ.obj q))
    (cM : ∀ m, mM'.obj (rM.obj m) ⟶ rM.obj (mM.obj m))
    (hcM : ∀ {m n} (f : m ⟶ n), mM'.map (rM.map f) ≫ cM n = cM m ≫ rM.map (mM.map f))
    (hα : ∀ z, α' (rD.obj z) ≫ mM'.map (nΘ.hom.app z) ≫ cM (Θ.obj z) =
      Θ'.map (cD z) ≫ nΘ.hom.app (mD.obj z) ≫ rM.map (α z))
    (hβ : ∀ q, β'.hom.app (rQ.obj q) ≫ mM'.map (nΦ.hom.app q) ≫ cM (Φ.obj q) =
      Φ'.map (cQ q) ≫ nΦ.hom.app (mQ.obj q) ≫ rM.map (β.hom.app q)) (z : D) :
    γ'.hom.app (rD.obj z) ≫ mQ'.map (nΨ.hom.app z) ≫ cQ (Ψ.obj z) =
      Ψ'.map (cD z) ≫ nΨ.hom.app (mD.obj z) ≫ rQ.map (γ.hom.app z) := by
  apply Φ'.map_injective
  have n1 : Φ'.map (Ψ'.map (cD z)) ≫ σ'.hom.app (rD.obj (mD.obj z)) =
      σ'.hom.app (mD'.obj (rD.obj z)) ≫ Θ'.map (cD z) := σ'.hom.naturality (cD z)
  have n2 : Φ'.map (mQ'.map (nΨ.hom.app z)) ≫ β'.hom.app (rQ.obj (Ψ.obj z)) =
      β'.hom.app (Ψ'.obj (rD.obj z)) ≫ mM'.map (Φ'.map (nΨ.hom.app z)) :=
    β'.hom.naturality (nΨ.hom.app z)
  have n3 : Φ'.map (rQ.map (γ.hom.app z)) ≫ nΦ.hom.app (mQ.obj (Ψ.obj z)) =
      nΦ.hom.app (Ψ.obj (mD.obj z)) ≫ rM.map (Φ.map (γ.hom.app z)) := nΦ.hom.naturality (γ.hom.app z)
  have k1 := congrArg rM.map (key z)
  have h1 := congrArg mM'.map (hσ z)
  simp only [Functor.map_comp] at k1 h1
  rw [← cancel_mono (nΦ.hom.app (mQ.obj (Ψ.obj z))), ← cancel_mono (rM.map (β.hom.app (Ψ.obj z))),
    ← cancel_mono (rM.map (mM.map (σ.hom.app z)))]
  simp only [Functor.map_comp, Category.assoc]
  have L : Φ'.map (γ'.hom.app (rD.obj z)) ≫ Φ'.map (mQ'.map (nΨ.hom.app z)) ≫ Φ'.map (cQ (Ψ.obj z)) ≫
      nΦ.hom.app (mQ.obj (Ψ.obj z)) ≫ rM.map (β.hom.app (Ψ.obj z)) ≫ rM.map (mM.map (σ.hom.app z)) =
      σ'.hom.app (mD'.obj (rD.obj z)) ≫ α' (rD.obj z) ≫ mM'.map (nΘ.hom.app z) ≫
        cM (Θ.obj z) := by
    have h := hβ (Ψ.obj z)
    erw [← reassoc_of% h, reassoc_of% n2, ← hcM (σ.hom.app z), reassoc_of% h1,
      reassoc_of% (key' (rD.obj z))]
  have Rr : Φ'.map (Ψ'.map (cD z)) ≫ Φ'.map (nΨ.hom.app (mD.obj z)) ≫ Φ'.map (rQ.map (γ.hom.app z)) ≫
      nΦ.hom.app (mQ.obj (Ψ.obj z)) ≫ rM.map (β.hom.app (Ψ.obj z)) ≫ rM.map (mM.map (σ.hom.app z)) =
      σ'.hom.app (mD'.obj (rD.obj z)) ≫ Θ'.map (cD z) ≫ nΘ.hom.app (mD.obj z) ≫
        rM.map (α z) := by
    erw [reassoc_of% n3, k1, reassoc_of% (hσ (mD.obj z)), reassoc_of% n1]
  exact L.trans ((congrArg _ (hα z)).trans Rr.symm)

/-- The comparison `γ` with its defining equation, along a fully faithful `Φ` (step 7). -/
theorem exists_descended {D Q M : Type*} [Category D] [Category Q] [Category M]
    {Ψ : D ⥤ Q} {Φ : Q ⥤ M} {Θ : D ⥤ M} (σ : Ψ ⋙ Φ ≅ Θ) [Φ.Full] [Φ.Faithful]
    {mD : D ⥤ D} {mQ : Q ⥤ Q} {mM : M ⥤ M}
    (α : mD ⋙ Θ ≅ Θ ⋙ mM) (β : mQ ⋙ Φ ≅ Φ ⋙ mM) :
    ∃ γ : mD ⋙ Ψ ≅ Ψ ⋙ mQ, ∀ z,
      Φ.map (γ.hom.app z) ≫ β.hom.app (Ψ.obj z) ≫ mM.map (σ.hom.app z) =
        σ.hom.app (mD.obj z) ≫ α.hom.app z := by
  let δ : (mD ⋙ Ψ) ⋙ Φ ≅ (Ψ ⋙ mQ) ⋙ Φ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft mD σ ≪≫ α ≪≫
      Functor.isoWhiskerRight σ.symm mM ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft Ψ β.symm ≪≫ (Functor.associator _ _ _).symm
  refine ⟨((Functor.FullyFaithful.ofFullyFaithful Φ).whiskeringRight D).preimageIso δ, fun z => ?_⟩
  have h : Φ.map ((((Functor.FullyFaithful.ofFullyFaithful Φ).whiskeringRight D).preimageIso
      δ).hom.app z) = δ.hom.app z :=
    congrArg (fun k => NatTrans.app k z)
      (((Functor.FullyFaithful.ofFullyFaithful Φ).whiskeringRight D).map_preimage δ.hom)
  rw [h]
  simp [δ, ← Functor.map_comp]

/-! ### Laws of a composite comparison `μ` followed by an equivariant `a` -/

section Comp
variable {D C N : Type*} [Category D] [Category C] [Category N] {Λ : D ⥤ C} {φ : C ⥤ N}

/-- The unit law of a composite comparison. -/
theorem composite_unit {mD : D ⥤ D} {mC : C ⥤ C} {mN : N ⥤ N} (μ : mD ⋙ Λ ≅ Λ ⋙ mC)
    (a : mC ⋙ φ ≅ φ ⋙ mN) (uD : 𝟭 D ≅ mD) (uC : 𝟭 C ≅ mC) (uN : 𝟭 N ≅ mN)
    (hμ : ∀ z, Λ.map (uD.hom.app z) ≫ μ.hom.app z = uC.hom.app (Λ.obj z))
    (ha : ∀ c, φ.map (uC.hom.app c) ≫ a.hom.app c = uN.hom.app (φ.obj c)) (z : D) :
    (Λ ⋙ φ).map (uD.hom.app z) ≫ φ.map (μ.hom.app z) ≫ a.hom.app (Λ.obj z) =
      uN.hom.app ((Λ ⋙ φ).obj z) := by
  change φ.map (Λ.map (uD.hom.app z)) ≫ φ.map (μ.hom.app z) ≫ a.hom.app (Λ.obj z) =
      uN.hom.app (φ.obj (Λ.obj z))
  have h := congrArg φ.map (hμ z)
  rw [φ.map_comp] at h
  rw [reassoc_of% h]; exact ha _

/-- The multiplication law of a composite comparison. -/
theorem composite_assoc {mD nD kD : D ⥤ D} {mC nC kC : C ⥤ C} {mN nN kN : N ⥤ N}
    (μ : mD ⋙ Λ ≅ Λ ⋙ mC) (ν : nD ⋙ Λ ≅ Λ ⋙ nC) (κ : kD ⋙ Λ ≅ Λ ⋙ kC)
    (a : mC ⋙ φ ≅ φ ⋙ mN) (b : nC ⋙ φ ≅ φ ⋙ nN) (c : kC ⋙ φ ≅ φ ⋙ kN)
    (aD : kD ≅ nD ⋙ mD) (aC : kC ≅ nC ⋙ mC) (aN : kN ≅ nN ⋙ mN)
    (hμ : ∀ z, κ.hom.app z ≫ aC.hom.app (Λ.obj z) =
      Λ.map (aD.hom.app z) ≫ μ.hom.app (nD.obj z) ≫ mC.map (ν.hom.app z))
    (ha : ∀ x, c.hom.app x ≫ aN.hom.app (φ.obj x) =
      φ.map (aC.hom.app x) ≫ a.hom.app (nC.obj x) ≫ mN.map (b.hom.app x)) (z : D) :
    (φ.map (κ.hom.app z) ≫ c.hom.app (Λ.obj z)) ≫ aN.hom.app ((Λ ⋙ φ).obj z) =
      (Λ ⋙ φ).map (aD.hom.app z) ≫
        (φ.map (μ.hom.app (nD.obj z)) ≫ a.hom.app (Λ.obj (nD.obj z))) ≫
        mN.map (φ.map (ν.hom.app z) ≫ b.hom.app (Λ.obj z)) := by
  change (φ.map (κ.hom.app z) ≫ c.hom.app (Λ.obj z)) ≫ aN.hom.app (φ.obj (Λ.obj z)) =
      φ.map (Λ.map (aD.hom.app z)) ≫
        (φ.map (μ.hom.app (nD.obj z)) ≫ a.hom.app (Λ.obj (nD.obj z))) ≫
        mN.map (φ.map (ν.hom.app z) ≫ b.hom.app (Λ.obj z))
  have h := congrArg φ.map (hμ z)
  have n : φ.map (mC.map (ν.hom.app z)) ≫ a.hom.app (nC.obj (Λ.obj z)) =
      a.hom.app (Λ.obj (nD.obj z)) ≫ mN.map (φ.map (ν.hom.app z)) := a.hom.naturality (ν.hom.app z)
  simp only [Functor.map_comp] at h
  simp only [Functor.map_comp, Category.assoc]
  erw [ha, reassoc_of% h, reassoc_of% n]

/-- The value-at-zero law of a composite comparison. -/
theorem composite_zero {E E' : Type*} [Category E] [Category E'] {mD : D ⥤ D} {mC : C ⥤ C} {mN : N ⥤ N}
    (μ : mD ⋙ Λ ≅ Λ ⋙ mC) (a : mC ⋙ φ ≅ φ ⋙ mN)
    {pD : D ⥤ E} {pC : C ⥤ E'} {pN : N ⥤ E'} {t : E ⥤ E'} {eD : E ⥤ D} {eC : E' ⥤ C} {eN : E' ⥤ N}
    (zD : mD ≅ pD ⋙ eD) (zC : mC ≅ pC ⋙ eC) (zN : mN ≅ pN ⋙ eN)
    (ζμ : eD ⋙ Λ ≅ t ⋙ eC) (ζφ : eC ⋙ φ ≅ eN) (ov : φ ⋙ pN ≅ pC) (cc : Λ ⋙ pC ≅ pD ⋙ t)
    (cl : (Λ ⋙ φ) ⋙ pN ≅ pD ⋙ t) (hcl : ∀ z, cl.hom.app z = ov.hom.app (Λ.obj z) ≫ cc.hom.app z)
    (hμ : ∀ z, Λ.map (zD.hom.app z) ≫ ζμ.hom.app (pD.obj z) =
      μ.hom.app z ≫ zC.hom.app (Λ.obj z) ≫ eC.map (cc.hom.app z))
    (ha : ∀ c, φ.map (zC.hom.app c) ≫ ζφ.hom.app (pC.obj c) =
      a.hom.app c ≫ zN.hom.app (φ.obj c) ≫ eN.map (ov.hom.app c)) (z : D) :
    (Λ ⋙ φ).map (zD.hom.app z) ≫
        (Functor.isoWhiskerRight ζμ φ ≪≫ Functor.isoWhiskerLeft t ζφ).hom.app (pD.obj z) =
      (φ.map (μ.hom.app z) ≫ a.hom.app (Λ.obj z)) ≫ zN.hom.app ((Λ ⋙ φ).obj z) ≫
        eN.map (cl.hom.app z) := by
  rw [hcl]
  change φ.map (Λ.map (zD.hom.app z)) ≫ φ.map (ζμ.hom.app (pD.obj z)) ≫
      ζφ.hom.app (t.obj (pD.obj z)) =
    (φ.map (μ.hom.app z) ≫ a.hom.app (Λ.obj z)) ≫ zN.hom.app (φ.obj (Λ.obj z)) ≫
      eN.map (ov.hom.app (Λ.obj z) ≫ cc.hom.app z)
  have h := congrArg φ.map (hμ z)
  have n : φ.map (eC.map (cc.hom.app z)) ≫ ζφ.hom.app (t.obj (pD.obj z)) =
      ζφ.hom.app (pC.obj (Λ.obj z)) ≫ eN.map (cc.hom.app z) := ζφ.hom.naturality (cc.hom.app z)
  simp only [Functor.map_comp] at h
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% h, n, reassoc_of% (ha (Λ.obj z))]

/-- The restriction law of a composite comparison. -/
theorem composite_restrict {D' C' N' : Type*} [Category D'] [Category C'] [Category N']
    {Λ' : D' ⥤ C'} {φ' : C' ⥤ N'} {rD : D ⥤ D'} {rC : C ⥤ C'} {rN : N ⥤ N'}
    (nΛ : rD ⋙ Λ' ≅ Λ ⋙ rC) (nφ : rC ⋙ φ' ≅ φ ⋙ rN)
    {mD : D ⥤ D} {mC : C ⥤ C} {mN : N ⥤ N} {mD' : D' ⥤ D'} {mC' : C' ⥤ C'} {mN' : N' ⥤ N'}
    (μ : mD ⋙ Λ ≅ Λ ⋙ mC) (a : mC ⋙ φ ≅ φ ⋙ mN)
    (μ' : mD' ⋙ Λ' ≅ Λ' ⋙ mC') (a' : mC' ⋙ φ' ≅ φ' ⋙ mN')
    (cD : ∀ z, mD'.obj (rD.obj z) ⟶ rD.obj (mD.obj z)) (cC : ∀ c, mC'.obj (rC.obj c) ⟶ rC.obj (mC.obj c))
    (cN : ∀ n, mN'.obj (rN.obj n) ⟶ rN.obj (mN.obj n))
    (hμ : ∀ z, μ'.hom.app (rD.obj z) ≫ mC'.map (nΛ.hom.app z) ≫ cC (Λ.obj z) =
      Λ'.map (cD z) ≫ nΛ.hom.app (mD.obj z) ≫ rC.map (μ.hom.app z))
    (ha : ∀ c, a'.hom.app (rC.obj c) ≫ mN'.map (nφ.hom.app c) ≫ cN (φ.obj c) =
      φ'.map (cC c) ≫ nφ.hom.app (mC.obj c) ≫ rN.map (a.hom.app c)) (z : D) :
    (φ'.map (μ'.hom.app (rD.obj z)) ≫ a'.hom.app (Λ'.obj (rD.obj z))) ≫
        mN'.map (φ'.map (nΛ.hom.app z) ≫ nφ.hom.app (Λ.obj z)) ≫ cN (φ.obj (Λ.obj z)) =
      φ'.map (Λ'.map (cD z)) ≫ (φ'.map (nΛ.hom.app (mD.obj z)) ≫ nφ.hom.app (Λ.obj (mD.obj z))) ≫
        rN.map (φ.map (μ.hom.app z) ≫ a.hom.app (Λ.obj z)) := by
  have h := congrArg φ'.map (hμ z)
  have n1 : φ'.map (mC'.map (nΛ.hom.app z)) ≫ a'.hom.app (rC.obj (Λ.obj z)) =
      a'.hom.app (Λ'.obj (rD.obj z)) ≫ mN'.map (φ'.map (nΛ.hom.app z)) :=
    a'.hom.naturality (nΛ.hom.app z)
  have n2 : φ'.map (rC.map (μ.hom.app z)) ≫ nφ.hom.app (mC.obj (Λ.obj z)) =
      nφ.hom.app (Λ.obj (mD.obj z)) ≫ rN.map (φ.map (μ.hom.app z)) := nφ.hom.naturality (μ.hom.app z)
  simp only [Functor.map_comp] at h
  simp only [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% n1, ha, reassoc_of% h, reassoc_of% n2]
end Comp

/-- The comparison `γ` into a chart pullback `N ×_X U` (`U` with at most one map between any two
objects), from its first component `α ≫ β⁻¹` and any second component `δ` compatible over `X`. -/
theorem exists_pullback_comparison {D N X U : Type*} [Category D] [Category N] [Category X]
    [Category U] (hU : ∀ {x y : U} (f g : x ⟶ y), f = g) {P : N ⥤ X} {G : U ⥤ X}
    {Ψ : D ⥤ CategoricalPullback P G} {mD : D ⥤ D}
    {mQ : CategoricalPullback P G ⥤ CategoricalPullback P G} {mN : N ⥤ N}
    (α : mD ⋙ Ψ ⋙ CategoricalPullback.π₁ P G ≅ (Ψ ⋙ CategoricalPullback.π₁ P G) ⋙ mN)
    (β : mQ ⋙ CategoricalPullback.π₁ P G ≅ CategoricalPullback.π₁ P G ⋙ mN)
    (δ : ∀ z, (Ψ.obj (mD.obj z)).snd ≅ (mQ.obj (Ψ.obj z)).snd)
    (α₀ : ∀ z, (Ψ.obj (mD.obj z)).fst ⟶ mN.obj (Ψ.obj z).fst) (hα₀ : ∀ z, α₀ z = α.hom.app z)
    (β₀ : ∀ q, (mQ.obj q).fst ⟶ mN.obj q.fst) (hβ₀ : ∀ q, β.hom.app q = β₀ q)
    (β₁ : ∀ q : CategoricalPullback P G, mN.obj q.fst ⟶ (mQ.obj q).fst) (hβ₁ : ∀ q, β.inv.app q = β₁ q)
    (h : ∀ z, P.map (α₀ z ≫ β₁ (Ψ.obj z)) ≫ (mQ.obj (Ψ.obj z)).iso.hom =
      (Ψ.obj (mD.obj z)).iso.hom ≫ G.map (δ z).hom) :
    ∃ γ : mD ⋙ Ψ ≅ Ψ ⋙ mQ, ∀ z, (γ.hom.app z).fst ≫ β₀ (Ψ.obj z) = α₀ z := by
  let κ : mD ⋙ Ψ ⋙ CategoricalPullback.π₁ P G ≅ (Ψ ⋙ mQ) ⋙ CategoricalPullback.π₁ P G :=
    α ≪≫ Functor.isoWhiskerLeft Ψ β.symm
  have hκ : ∀ z, κ.hom.app z = α₀ z ≫ β₁ (Ψ.obj z) := fun z =>
    (congrArg₂ (· ≫ ·) (hα₀ z).symm (hβ₁ (Ψ.obj z)))
  refine ⟨NatIso.ofComponents (fun z => CategoricalPullback.mkIso (κ.app z) (δ z) ?_)
    (fun {z z'} f => CategoricalPullback.hom_ext (κ.hom.naturality f) (hU _ _)), fun z => ?_⟩
  · exact (congrArg (fun k => P.map k ≫ (mQ.obj (Ψ.obj z)).iso.hom) (hκ z)).trans (h z)
  · change κ.hom.app z ≫ β₀ (Ψ.obj z) = α₀ z
    have e : β₁ (Ψ.obj z) ≫ β₀ (Ψ.obj z) = 𝟙 _ := by
      rw [← hβ₁, ← hβ₀]; exact β.inv_hom_id_app (Ψ.obj z)
    rw [hκ]
    exact (Category.assoc _ _ _).trans ((congrArg (α₀ z ≫ ·) e).trans (Category.comp_id _))

/-- Two morphisms and an inverse isomorphism over matching morphisms of the base compose over
the composite. -/
theorem over_chase {N X U : Type*} [Category N] [Category X] [Category U] {P : N ⥤ X} {G : U ⥤ X}
    {a b c d : N} {u u₁ u' : U} (f : a ⟶ b) (g : b ⟶ c) (k : d ≅ c) (iN : P.obj d ⟶ G.obj u')
    (iΨ : P.obj a ⟶ G.obj u₁) (r : P.obj c ⟶ G.obj u) (ON : u' ≅ u) (OC : u₁ ⟶ u)
    (h1 : P.map k.hom ≫ r = iN ≫ G.map ON.hom) (h2 : P.map f ≫ P.map g ≫ r = iΨ ≫ G.map OC) :
    P.map ((f ≫ g) ≫ k.inv) ≫ iN = iΨ ≫ G.map (OC ≫ ON.inv) := by
  have e : iN = P.map k.hom ≫ r ≫ G.map ON.inv := by
    rw [reassoc_of% h1, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id]
  have e' := congrArg (· ≫ G.map ON.inv) h2
  simp only [Category.assoc] at e'
  rw [e]
  simp only [Functor.map_comp, Category.assoc]
  rw [← P.map_comp_assoc k.inv k.hom, Iso.inv_hom_id, P.map_id, Category.id_comp]
  exact e'

end HodgeAtoms.IntrinsicConeDescent
