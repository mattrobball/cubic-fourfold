module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- The pullback of a basis of sections over an affine open is a basis of the pulled-back sheaf
over every affine open mapping into it. -/
theorem exists_basis_pullbackSectionsLE {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) {ι : Type*} (b : Module.Basis ι Γ(X, U) Γ(M, U)) :
    ∃ b' : Module.Basis ι Γ(Y, V) Γ((Scheme.Modules.pullback g).obj M, V),
      ∀ i, b' i = Scheme.Hom.pullbackSectionsLE g M U V hVU (b i) := by
  letI : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V hVU).hom.toAlgebra
  letI : Module Γ(X, U) Γ((Scheme.Modules.pullback g).obj M, V) :=
    Module.compHom _ (g.appLE U V hVU).hom
  haveI : IsScalarTower Γ(X, U) Γ(Y, V) Γ((Scheme.Modules.pullback g).obj M, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let φ : Γ(M, U) →ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback g).obj M, V) :=
    { toFun := Scheme.Hom.pullbackSectionsLE g M U V hVU
      map_add' := fun x y => map_add (Scheme.Hom.pullbackSectionsLE g M U V hVU) x y
      map_smul' := fun c x => (Scheme.Hom.pullbackSectionsLE g M U V hVU).map_smulₛₗ c x }
  have h := Scheme.Hom.isBaseChange_pullbackSectionsLE g M hU hV hVU (fun _ => rfl) φ
    (fun _ => rfl)
  exact ⟨h.basis b, fun i => h.basis_apply b i⟩

/-- The value of a function at a complex point is its pullback along the point. -/
theorem complexPoint_inv_evaluate_eq_appLE {Y : Over (Spec ↧ℂ)} (O : Y.left.Opens)
    (s : Γ(Y.left, O)) (w : ComplexPoint Y) (h : (⊤ : (Spec ↧ℂ).Opens) ≤ w.left ⁻¹ᵁ O) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (Point.evaluate O s w) =
      w.left.appLE O ⊤ h s := by
  have h' : w.underlying ∈ O :=
    h (x := IsLocalRing.closedPoint ℂ) (show _ from trivial)
  have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.germ_stalkClosedPointTo (f := w.left) O
      (show w.left (IsLocalRing.closedPoint ℂ) ∈ O from h'))) s
  have h3 : Point.evaluate O s w =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (w.left.appLE O ⊤ h s) := by
    rw [Point.evaluate, dite_eq_left h']
    simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply] at h2 ⊢
    exact h2
  rw [h3]
  exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _

/-- A complex point lying in an open factors through it. -/
theorem complexPoint_top_le_preimage {Y : Over (Spec ↧ℂ)} (w : ComplexPoint Y)
    {O : Y.left.Opens} (h : w.underlying ∈ O) : (⊤ : (Spec ↧ℂ).Opens) ≤ w.left ⁻¹ᵁ O := by
  intro p _
  have hp : p = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ p _
  subst hp
  exact h

/-- Evaluating a pulled-back function at a complex point is evaluating the function at the image
point. -/
theorem complexPoint_evaluate_appLE {Y Z : Over (Spec ↧ℂ)} (f : Y ⟶ Z) {U : Z.left.Opens}
    {V : Y.left.Opens} (hVU : V ≤ f.left ⁻¹ᵁ U) (s : Γ(Z.left, U)) (w : ComplexPoint Y)
    (hw : w.underlying ∈ V) :
    Point.evaluate V (f.left.appLE U V hVU s) w =
      Point.evaluate U s (Point.continuousMap f w) := by
  have h1 := complexPoint_top_le_preimage w hw
  have h2 : (⊤ : (Spec ↧ℂ).Opens) ≤ (w.left ≫ f.left) ⁻¹ᵁ U :=
    h1.trans ((TopologicalSpace.Opens.map w.left.base).map (homOfLE hVU)).le
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).injective
  refine (complexPoint_inv_evaluate_eq_appLE V _ w h1).trans
    (Eq.trans ?_ (complexPoint_inv_evaluate_eq_appLE U s (Point.continuousMap f w) h2).symm)
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.appLE_comp_appLE w.left f.left U V ⊤ hVU h1)) s

end HodgeAtoms
