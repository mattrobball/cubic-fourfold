module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.two_term_class

/-!
# The signed dual of the two-term complex of a map

The signed dual of the complex of a map `d`, in degrees minus one and zero, is the complex of the
dual of `d`, in degrees zero and one.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Cancellation of an isomorphism in a composite of four maps. -/
private theorem cancel_middle {A : Type*} [Category* A] {a b c d e : A} (s : a ⟶ b) (i : c ≅ b)
    (t : b ⟶ d) (u : d ⟶ e) : (s ≫ i.inv) ≫ i.hom ≫ t ≫ u = s ≫ t ≫ u := by
  rw [Category.assoc, Iso.inv_hom_id_assoc]

/-- As `cancel_middle`, with a sign. -/
private theorem neg_cancel_middle {A : Type*} [Category* A] [Preadditive A] {a b c d e : A}
    (s : a ⟶ b) (i : c ≅ b) (t : b ⟶ d) (u : d ⟶ e) :
    (-(s ≫ i.inv)) ≫ i.hom ≫ t ≫ u = -(s ≫ t ≫ u) := by
  rw [Preadditive.neg_comp, cancel_middle]

/-- The signed dual of the complex of a map `d : M ⟶ N` in degrees minus one and zero is isomorphic
to the complex of the dual of `d` in degrees zero and one, by the identity in degree zero and minus
the identity in degree one. -/
theorem exists_twoTermDualIso {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {M N : SheafOfModules.{w} (ringCatSheaf R)} (d : M ⟶ N) :
    ∃ e : (sheafCochainDual R).obj
        (op ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj (Arrow.mk d))) ≅
      (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj
        (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map d.op)),
      e.hom.f 0 =
        (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 0).hom ≫
          (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map
            (HomologicalComplex.doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
              (by decide)).inv.op ≫
          (HomologicalComplex.doubleXIso₀ (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map d.op)).hom
              (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).inv ∧
      e.hom.f 1 =
        -((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1).hom ≫
          (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map
            (HomologicalComplex.doubleXIso₀ d
              (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).inv.op ≫
          (HomologicalComplex.doubleXIso₁ (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map d.op)).hom
              (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)).inv) := by
  let D := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let P := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj (Arrow.mk d)
  have hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i) := fun i h h' =>
    HomologicalComplex.isZero_double_X d hrel i h h'
  let i₀ : P.X (-1) ≅ M := HomologicalComplex.doubleXIso₀ d hrel
  let i₁ : P.X 0 ≅ N := HomologicalComplex.doubleXIso₁ d hrel (by decide)
  have hd : P.d (-1) 0 = i₀.hom ≫ d ≫ i₁.inv := HomologicalComplex.double_d d hrel (by decide)
  have hc : i₁.inv.op ≫ d.op = (P.d (-1) 0).op ≫ i₀.inv.op := by
    rw [← op_comp, ← op_comp, hd, Iso.inv_hom_id_assoc]
  let t : Arrow.mk (D.map (P.d (-1) 0).op) ≅ Arrow.mk (D.map d.op) :=
    Arrow.isoMk (D.mapIso i₁.symm.op) (D.mapIso i₀.symm.op)
      ((D.map_comp _ _).symm.trans ((congrArg D.map hc).trans (D.map_comp _ _)))
  refine ⟨sheafCochainDualTwoTermIso R P hP ≪≫
    (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).mapIso t, ?_, ?_⟩
  · have h := congrArg₂ (· ≫ ·) (sheafCochainDualTwoTermIso_hom_f_zero R P hP)
      (cochainDoubleFunctor_map_f0_mk 0 t.hom)
    exact h.trans (cancel_middle _ _ _ _)
  · have h := congrArg₂ (· ≫ ·) (sheafCochainDualTwoTermIso_hom_f_one R P hP)
      (cochainDoubleFunctor_map_f1_zero_mk t.hom)
    exact h.trans (neg_cancel_middle _ _ _ _)

/-- If an isomorphism is, up to a sign, a composite of maps the outer two of which are invertible, then
its inverse is computed on the inverse of the last one by a section of the middle one. -/
private theorem comp_inv_of_eq_neg {A : Type*} [Category* A] [Preadditive A] {X a b c : A}
    (e : X ≅ c) (s : X ≅ a) (u : a ⟶ b) (t : c ≅ b) (h : e.hom = -(s.hom ≫ u ≫ t.inv))
    {u' : b ⟶ a} (hu : u' ≫ u = 𝟙 b) : t.inv ≫ e.inv = -(u' ≫ s.inv) := by
  rw [Iso.comp_inv_eq, h, Preadditive.neg_comp_neg, Category.assoc, Iso.inv_hom_id_assoc,
    reassoc_of% hu]

/-- The isomorphism of the signed dual of the complex of `d` with the complex of the dual of `d` has as
inverse, on the dual of the source of `d`, minus the identity. -/
theorem exists_twoTermDualIso_inv {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {M N : SheafOfModules.{w} (ringCatSheaf R)} (d : M ⟶ N) :
    let D := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
    let P := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj (Arrow.mk d)
    let s₁ : ((sheafCochainDual R).obj (op P)).X 1 ≅ D.obj (op (P.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let i₀ : P.X (-1) ≅ M := HomologicalComplex.doubleXIso₀ d
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
    ∃ e : (sheafCochainDual R).obj (op P) ≅
        (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj (Arrow.mk (D.map d.op)),
      doubleInclusion (Arrow.mk (D.map d.op)) ≫ e.inv.f 1 = -(D.map i₀.hom.op ≫ s₁.inv) := by
  intro D P s₁ i₀
  obtain ⟨e, -, he⟩ := exists_twoTermDualIso R d
  refine ⟨e, ?_⟩
  rw [doubleInclusion_eq]
  exact comp_inv_of_eq_neg ((HomologicalComplex.eval _ (ComplexShape.up ℤ) 1).mapIso e) s₁
    (D.map i₀.inv.op) (HomologicalComplex.doubleXIso₁ (Arrow.mk (D.map d.op)).hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)) he
    ((D.map_comp _ _).symm.trans ((congrArg D.map (congrArg Quiver.Hom.op i₀.inv_hom_id)).trans
      (D.map_id _)))

end HodgeAtoms.Stack
