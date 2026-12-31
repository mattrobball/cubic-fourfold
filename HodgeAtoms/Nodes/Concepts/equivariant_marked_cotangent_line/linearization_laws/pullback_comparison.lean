module

public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull

/-!
# Comparing maps out of two pullbacks of a module
-/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

/-- Pulling back a map which carries one map to another carries the composites with a further map
to one another. -/
theorem dmModulePullbackHom_comp_composite {T E C : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T) (hE : IsDeligneMumford E) (hC : IsDeligneMumford C)
    (k : StackInGroupoids.Hom T E) {p a : StackInGroupoids.Hom E C}
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing E.toSchPseudofunctor))}
    {P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
    (dp : (dmModulePullback p hC hE).obj M ⟶ N) (da : (dmModulePullback a hC hE).obj M ⟶ N)
    (θ : (dmModulePullback a hC hE).obj M ⟶ (dmModulePullback p hC hE).obj M)
    (hθ : θ ≫ dp = da) (dk : (dmModulePullback k hE hT).obj N ⟶ P) :
    dmModulePullbackHom k hT hE hC θ ≫ (dmModulePullbackComp k p hT hE hC).inv.app M ≫
        (dmModulePullback k hE hT).map dp ≫ dk =
      (dmModulePullbackComp k a hT hE hC).inv.app M ≫ (dmModulePullback k hE hT).map da ≫ dk := by
  subst hθ
  rw [dmModulePullbackHom_def, Functor.map_comp]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_app_assoc]

/-- Three morphisms which carry compatible maps to one object to one another satisfy the cocycle
condition when one of the maps is a monomorphism. -/
theorem cocycle_of_mono {𝒜 : Type*} [Category* 𝒜] {A₁ A₂ A₃ B₁ B₂ B₃ Z : 𝒜}
    {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂} {φ₃ : A₃ ⟶ B₃} {a₁ : A₁ ⟶ Z} {a₂ : A₂ ⟶ Z} {a₃ : A₃ ⟶ Z}
    {b₁ : B₁ ⟶ Z} {b₂ : B₂ ⟶ Z} {b₃ : B₃ ⟶ Z} (h₁ : φ₁ ≫ b₁ = a₁) (h₂ : φ₂ ≫ b₂ = a₂)
    (h₃ : φ₃ ≫ b₃ = a₃) (eA : A₁ = A₂) (eB : B₁ = B₃) (e : B₂ = A₃)
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₃) (hab : HEq b₂ a₃) [Mono b₃] :
    HEq φ₁ (φ₂ ≫ eqToHom e ≫ φ₃) := by
  subst eA eB e
  cases eq_of_heq ha
  cases eq_of_heq hb
  cases eq_of_heq hab
  apply heq_of_eq
  rw [← cancel_mono b₁, eqToHom_refl, Category.id_comp, Category.assoc, h₃, h₂, h₁]

/-- A morphism which carries a monomorphism to itself is the identity. -/
theorem heq_id_of_mono {𝒜 : Type*} [Category* 𝒜] {A B I Z : 𝒜} {φ : A ⟶ B}
    {a : A ⟶ Z} {b : B ⟶ Z} {i : I ⟶ Z} (h : φ ≫ b = a) (eA : A = I) (eB : B = I)
    (ha : HEq a i) (hb : HEq b i) [Mono i] : HEq φ (𝟙 I) := by
  subst eA eB
  cases eq_of_heq ha
  cases eq_of_heq hb
  apply heq_of_eq
  rw [← cancel_mono b, h, Category.id_comp]

end HodgeAtoms
