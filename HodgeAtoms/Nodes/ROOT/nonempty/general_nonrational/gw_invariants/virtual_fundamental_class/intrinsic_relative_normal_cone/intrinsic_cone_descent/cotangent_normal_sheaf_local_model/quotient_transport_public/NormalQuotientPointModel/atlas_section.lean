module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlasAlong
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap

/-!
# Points of the atlas of a conormal quotient have sections of their torsors
-/

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- A map to a pullback, followed by the first projection and by the map to the base, is the second component
followed by the other map to the base. -/
private theorem toPullback_fst_comp {C : Type*} [Category* C] {E E' T T' : C} {π' : E' ⟶ T'} {t : T ⟶ T'}
    [HasPullback π' t] {π : E ⟶ T} (f : E ⟶ pullback π' t) (h : f ≫ pullback.snd π' t = π) :
    (f ≫ pullback.fst π' t) ≫ π' = π ≫ t := by
  rw [Category.assoc, pullback.condition, reassoc_of% h]

/-- An object of the total category of a quotient which is isomorphic to a trivial torsor whose equivariant map
is the orbit map of a point `x` has a section, which is sent to `x`. -/
private theorem exists_section_of_iso {U : Scheme.{u}} {A C : Over U} [GrpObj A] [ModObj A C] {T : Over U}
    (x : T ⟶ C) (trivial : QuotientStackObj A C T) (e : trivial.E ≅ A ⊗ T)
    (hπ : trivial.π = e.hom ≫ CartesianMonoidalCategory.snd A T)
    (heps : trivial.eps = e.hom ≫ MonoidalCategory.tensorHom (𝟙 A) x ≫ γ[A, C])
    (a : (quotientSlice A C).CoGrothendieck)
    (k : a ≅ (⟨T, trivial⟩ : (quotientSlice A C).CoGrothendieck)) :
    ∃ σ : a.base ⟶ a.fiber.E, σ ≫ a.fiber.π = 𝟙 a.base ∧ σ ≫ a.fiber.eps = k.hom.base ≫ x := by
  let s : T ⟶ trivial.E :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit T ≫ η[A]) (𝟙 T) ≫ e.inv
  have hs₁ : s ≫ trivial.π = 𝟙 T := by simp [s, hπ]
  have hone : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit T ≫ η[A]) x ≫ γ[A, C] = x := by
    have h := ModObj.one_smul (M := A) C
    have h₁ : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit T ≫ η[A]) x =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit T) x ≫ η[A] ▷ C := by
      ext <;> simp
    rw [h₁, Category.assoc]
    refine (congrArg (_ ≫ ·) h).trans ?_
    simp
  have hs₂ : s ≫ trivial.eps = x := by
    refine Eq.trans ?_ hone
    simp only [s, heps, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc]
    congr 1
    ext <;> simp
  have hb : k.hom.base ≫ k.inv.base = 𝟙 a.base :=
    congrArg (fun m : a ⟶ a => m.base) k.hom_inv_id
  refine ⟨k.hom.base ≫ s ≫ normalQuotientCarrierMap k.inv, ?_, ?_⟩
  · have h₁ : normalQuotientCarrierMap k.inv ≫ a.fiber.π = trivial.π ≫ k.inv.base :=
      toPullback_fst_comp k.inv.fiber.u k.inv.fiber.overT
    rw [Category.assoc, Category.assoc, h₁, reassoc_of% hs₁, hb]
  · have h₂ : normalQuotientCarrierMap k.inv ≫ a.fiber.eps = trivial.eps :=
      (Category.assoc _ _ _).trans k.inv.fiber.commutes
    rw [Category.assoc, Category.assoc, h₂, hs₂]

set_option backward.isDefEq.respectTransparency false in
/-- Let `a` be an atlas of a conormal quotient by the conormal space `C`, and let `x` be a point of `C` over
`T`. Then the torsor of the point of the translation quotient given by `x` has a section whose image in `C`
is `x`, under an isomorphism of its base with `T` which is the identity on the underlying schemes. -/
theorem isConormalQuotientAtlasAlong.exists_section {U : Scheme.{u}} {I V : QuasicoherentSheaf U}
    {d : I ⟶ V} {Q : StackOver U}
    {atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor}
    {φ : StackOver.Hom Q (conormalTranslationQuotient d)}
    (h : isConormalQuotientAtlasAlong d Q atlas φ) (T : Over U)
    (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X) :
    letI := conormalTranslationGrpObjAdapter V
    letI := conormalTranslationAction d
    let z : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨T.left, ((atlas ≫ φ.left).app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩
    let g := (conormalQuotientTotal d).obj z
    ∃ (j : g.base ≅ T) (σ : g.base ⟶ g.fiber.E),
      Functor.IsHomLift (Over.forget U) (𝟙 T.left) j.hom ∧
      σ ≫ g.fiber.π = 𝟙 g.base ∧ σ ≫ g.fiber.eps = j.hom ≫ x := by
  letI := conormalTranslationGrpObjAdapter V
  letI := conormalTranslationAction d
  intro z g
  obtain ⟨trivial, e, hπ, -, heps, ⟨i⟩⟩ := h.trivialTorsor T x
  let k : g ≅ (⟨T, trivial⟩ : (quotientSlice _ _).CoGrothendieck) :=
    Functor.Fiber.fiberInclusion.mapIso i
  obtain ⟨σ, h₁, h₂⟩ := exists_section_of_iso x trivial e hπ heps g k
  have hk : Functor.IsHomLift (Over.forget U) (𝟙 T.left) k.hom.base := by
    have h₃ : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget U) (𝟙 T.left) k.hom := i.hom.2
    exact IsHomLift.of_fac _ _ _ (IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget U) (𝟙 T.left) k.hom)
      (IsHomLift.codomain_eq (Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget U) (𝟙 T.left) k.hom)
      (IsHomLift.fac (Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget U) (𝟙 T.left) k.hom)
  exact ⟨(Pseudofunctor.CoGrothendieck.forget _).mapIso k, σ, hk, h₁, h₂⟩

end HodgeAtoms.Stack
