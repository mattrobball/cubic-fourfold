module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.finiteLocallyFree_pullbackComp_unitality

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The explicit isomorphism of presheaves of sections induced by compatible pointwise
isomorphisms over the same scheme base. -/
def cartesianSchemeSections_isoOfPointwise
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (e : ∀ y : C, P.obj y ≅ Q.obj ((m).obj y))
    (heπ : ∀ y, (e y).hom ≫ σ.app ((m).obj y) = π.app y)
    (he : ∀ {y' y : C} (a : y' ⟶ y),
      (e y').hom ≫ Q.map ((m).map a) = P.map a ≫ (e y).hom) :
    cartesianSchemeSections π hπ ≅ (m).op ⋙ cartesianSchemeSections σ hσ := by
  let A := cartesianSchemeSections π hπ
  let A' := cartesianSchemeSections σ hσ
  let i (y : C) : A.obj (op y) ≃ A'.obj (op ((m).obj y)) :=
    { toFun := fun s => ⟨s.val ≫ (e y).hom, by
        change (s.val ≫ (e y).hom) ≫ σ.app ((m).obj y) = 𝟙 _
        rw [Category.assoc, heπ y]
        exact s.property⟩
      invFun := fun t => ⟨t.val ≫ (e y).inv, by
        change (t.val ≫ (e y).inv) ≫ π.app y = 𝟙 _
        rw [← heπ y, Category.assoc, Iso.inv_hom_id_assoc]
        exact t.property⟩
      left_inv := fun s => Subtype.ext (by
        dsimp only
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])
      right_inv := fun t => Subtype.ext (by
        dsimp only
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]) }
  refine NatIso.ofComponents (fun y => Equiv.toIso (i y.unop)) ?_
  intro y z a
  ext s
  apply Subtype.ext
  apply (hσ ((m).map a.unop)).hom_ext
  · change ((A.map a s).val ≫ (e z.unop).hom) ≫ Q.map ((m).map a.unop) =
      (A'.map ((m).map a.unop).op (i y.unop s)).val ≫ Q.map ((m).map a.unop)
    have hp : (A.map a s).val ≫ P.map a.unop = B.map ((m).map a.unop) ≫ s.val :=
      (hπ a.unop).lift_fst _ _ _
    have hq : (A'.map ((m).map a.unop).op (i y.unop s)).val ≫ Q.map ((m).map a.unop) =
        B.map ((m).map a.unop) ≫ (i y.unop s).val := (hσ ((m).map a.unop)).lift_fst _ _ _
    rw [Category.assoc, he a.unop, ← Category.assoc, hp, hq, Category.assoc]
    rfl
  · change ((A.map a s).val ≫ (e z.unop).hom) ≫ σ.app ((m).obj z.unop) =
      (A'.map ((m).map a.unop).op (i y.unop s)).val ≫ σ.app ((m).obj z.unop)
    rw [Category.assoc, heπ z.unop]
    exact (A.map a s).property.trans (A'.map ((m).map a.unop).op (i y.unop s)).property.symm

private theorem cartesianSchemeSections_isoOfPointwise_hom_app_val_aux
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (e : ∀ y : C, P.obj y ≅ Q.obj ((m).obj y))
    (heπ : ∀ y, (e y).hom ≫ σ.app ((m).obj y) = π.app y)
    (he : ∀ {y' y : C} (a : y' ⟶ y),
      (e y').hom ≫ Q.map ((m).map a) = P.map a ≫ (e y).hom)
    (y : C) (s : (cartesianSchemeSections π hπ).obj (op y)) :
    ((cartesianSchemeSections_isoOfPointwise m π σ hπ hσ e heπ he).hom.app (op y) s).val =
      s.val ≫ (e y).hom := rfl

/-- The component of `cartesianSchemeSections_isoOfPointwise` at `y` sends a
section `s` to the section with underlying map `s.val ≫ (e y).hom`. -/
theorem cartesianSchemeSections_isoOfPointwise_hom_app_val
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (e : ∀ y : C, P.obj y ≅ Q.obj ((m).obj y))
    (heπ : ∀ y, (e y).hom ≫ σ.app ((m).obj y) = π.app y)
    (he : ∀ {y' y : C} (a : y' ⟶ y),
      (e y').hom ≫ Q.map ((m).map a) = P.map a ≫ (e y).hom)
    (y : C) (s : (cartesianSchemeSections π hπ).obj (op y)) :
    ((cartesianSchemeSections_isoOfPointwise m π σ hπ hσ e heπ he).hom.app (op y) s).val =
      s.val ≫ (e y).hom :=
  cartesianSchemeSections_isoOfPointwise_hom_app_val_aux m π σ hπ hσ e heπ he y s

/-- Compatible pointwise isomorphisms over the same scheme base induce an isomorphism
of presheaves of sections, including when one family is precomposed along a functor. -/
@[blueprint "projective_bundle_pullback_sections_of_test_iso"]
theorem cartesianSchemeSections_iso_of_pointwise
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (e : ∀ y : C, P.obj y ≅ Q.obj ((m).obj y))
    (heπ : ∀ y, (e y).hom ≫ σ.app ((m).obj y) = π.app y)
    (he : ∀ {y' y : C} (a : y' ⟶ y),
      (e y').hom ≫ Q.map ((m).map a) = P.map a ≫ (e y).hom) :
    Nonempty (cartesianSchemeSections π hπ ≅ (m).op ⋙ cartesianSchemeSections σ hσ) :=
  ⟨cartesianSchemeSections_isoOfPointwise m π σ hπ hσ e heπ he⟩

/-- Compatible pointwise isomorphisms over the same scheme base induce an isomorphism
of presheaves of sections, including when one family is precomposed along a functor.
The isomorphism is defined by composing section values with the pointwise isomorphisms. -/
noncomputable def cartesianSchemeSectionsIso_of_pointwise
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (e : ∀ y : C, P.obj y ≅ Q.obj ((m).obj y))
    (heπ : ∀ y, (e y).hom ≫ σ.app ((m).obj y) = π.app y)
    (he : ∀ {y' y : C} (a : y' ⟶ y),
      (e y').hom ≫ Q.map ((m).map a) = P.map a ≫ (e y).hom) :
    cartesianSchemeSections π hπ ≅ (m).op ⋙ cartesianSchemeSections σ hσ :=
  cartesianSchemeSections_isoOfPointwise m π σ hπ hσ e heπ he

/-- The sections of the pointwise isomorphism `cartesianSchemeSectionsIso_of_pointwise`
are obtained by composing section values with the pointwise isomorphisms. -/
theorem cartesianSchemeSectionsIso_of_pointwise_hom_app_val
    {C D : Type*} [Category C] [Category D] (m : C ⥤ D)
    {P : C ⥤ Scheme.{u}} {Q B : D ⥤ Scheme.{u}} (π : P ⟶ m ⋙ B) (σ : Q ⟶ B)
    (hπ : NatTrans.Equifibered π) (hσ : NatTrans.Equifibered σ)
    (e : ∀ y : C, P.obj y ≅ Q.obj ((m).obj y))
    (heπ : ∀ y, (e y).hom ≫ σ.app ((m).obj y) = π.app y)
    (he : ∀ {y' y : C} (a : y' ⟶ y),
      (e y').hom ≫ Q.map ((m).map a) = P.map a ≫ (e y).hom)
    (y : C) (s : (cartesianSchemeSections π hπ).obj (op y)) :
    ((cartesianSchemeSectionsIso_of_pointwise m π σ hπ hσ e heπ he).hom.app (op y) s).val =
      s.val ≫ (e y).hom :=
  cartesianSchemeSections_isoOfPointwise_hom_app_val m π σ hπ hσ e heπ he y s

section NativeProjectivePullback

variable {S : Scheme.{u}} (X Y : StackOver S)
  (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
  (p : StackOver.Hom Y X) (F : StackFiniteLocallyFreeModule X.X) {r : ℕ}
  (hF : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (F.pullback x).rank t = r)

local notation "G" => (stackFiniteLocallyFree_pullback p.left F)
local notation "F_et" => stackFiniteLocallyFree_toEtale F
local notation "G_et" => stackFiniteLocallyFree_toEtale G
local notation "hF_et" => stackFiniteLocallyFree_toEtale_hasRank hX F r hF
local notation "hG_rank" => (fun y t => hF (Functor.obj (Pseudofunctor.CoGrothendieck.map p.left) y) t)
local notation "hG_et" => stackFiniteLocallyFree_toEtale_hasRank hY G r hG_rank
local notation "m" => (Pseudofunctor.CoGrothendieck.map p.left)

set_option backward.isDefEq.respectTransparency false in
/-- The core dual compatibility for the native pullback restriction: the
projective-bundle maps induced by the compatible native comparisons intertwine
the tautological dual pullbacks. -/
theorem projectiveBundleTestNativePullback_coreFLF
    (φ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hX F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x)
    (ψ : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y) ≅ (G).pullback y)
    {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y)
    (hθinv : (ψ y' ≪≫ (φ ((m).obj y')).symm).hom ≫
        (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).symm.hom =
      (stackProjNativeComparison Y.X hY G_et hG_et a).symm.hom ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map
          (ψ y ≪≫ (φ ((m).obj y)).symm).hom) :
    (FiniteLocallyFreeSheaf.pullbackComp (𝟙 y'.base) ((m).map a).base).inv.app
        (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint ((m).obj y))).dual ≫
      (FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).map
        (FiniteLocallyFreeSheaf.pullbackDualIso ((m).map a).base
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).op).symm).hom ≫
      ((FiniteLocallyFreeSheaf.pullbackId y'.base).app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y'))).dual ≪≫
        FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (ψ y' ≪≫ (φ ((m).obj y')).symm).op).hom =
    (FiniteLocallyFreeSheaf.pullbackComp a.base (𝟙 y.base)).inv.app
        (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint ((m).obj y))).dual ≫
      (FiniteLocallyFreeSheaf.pullback a.base).map
        ((FiniteLocallyFreeSheaf.pullbackId y.base).app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual ≪≫
          FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (ψ y ≪≫ (φ ((m).obj y)).symm).op).hom ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso a.base
        (projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY G_et hG_et a).op).symm).hom := by
  set EF : ∀ z : X.X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf z.base :=
    fun z => projectiveBundleTestModule hX F_et hF_et (projectiveBundlePoint z) with hEFdef
  set EG : ∀ z : Y.X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf z.base :=
    fun z => projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint z) with hEGdef
  have hid1 : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
      {F : FiniteLocallyFreeSheaf X} (φ : (FiniteLocallyFreeSheaf.pullback f).obj E ⟶ F),
      (FiniteLocallyFreeSheaf.pullbackComp (𝟙 X) f).inv.app E ≫
          (FiniteLocallyFreeSheaf.pullback (𝟙 X)).map φ ≫
          (FiniteLocallyFreeSheaf.pullbackId X).hom.app F =
        eqToHom (congrArg (fun g : X ⟶ Y => (FiniteLocallyFreeSheaf.pullback g).obj E)
          (Category.id_comp f)) ≫ φ := by
    intro X Y f E F φ
    calc (FiniteLocallyFreeSheaf.pullbackComp (𝟙 X) f).inv.app E ≫
            (FiniteLocallyFreeSheaf.pullback (𝟙 X)).map φ ≫
            (FiniteLocallyFreeSheaf.pullbackId X).hom.app F
        = (FiniteLocallyFreeSheaf.pullbackComp (𝟙 X) f).inv.app E ≫
            ((FiniteLocallyFreeSheaf.pullbackId X).hom.app _ ≫ φ) :=
          congrArg _ ((FiniteLocallyFreeSheaf.pullbackId X).hom.naturality φ)
      _ = eqToHom (congrArg
            (fun g : X ⟶ Y => (FiniteLocallyFreeSheaf.pullback g).obj E)
            (Category.id_comp f)) ≫ φ := by
          rw [← Category.assoc, finiteLocallyFree_pullbackComp_inv_id_app]
  have hθdual :
      FiniteLocallyFreeSheaf.dualFunctor.map
          (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).symm.hom.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (ψ y' ≪≫ (φ ((m).obj y')).symm).hom.op =
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback a.base).map
            (ψ y ≪≫ (φ ((m).obj y)).symm).hom).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (stackProjNativeComparison Y.X hY G_et hG_et a).symm.hom.op := by
    have h := congrArg (fun f => FiniteLocallyFreeSheaf.dualFunctor.map f.op) hθinv
    conv_lhs => erw [← Functor.map_comp, ← CategoryTheory.op_comp]
    conv_rhs => erw [← Functor.map_comp, ← CategoryTheory.op_comp]
    exact h
  have hnat : (FiniteLocallyFreeSheaf.pullbackDualIso ((m).map a).base
        (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint ((m).obj y)))).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback a.base).map
          (ψ y ≪≫ (φ ((m).obj y)).symm).hom).op =
    (FiniteLocallyFreeSheaf.pullback a.base).map
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (ψ y ≪≫ (φ ((m).obj y)).symm).hom.op) ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso a.base
        (projectiveBundleTestModule hY G_et hG_et
          (projectiveBundlePoint y))).hom :=
    (FiniteLocallyFreeSheaf.pullbackDualIso_naturality a.base
      (ψ y ≪≫ (φ ((m).obj y)).symm).hom).symm
  have hdualSymm : (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).op).symm.hom =
      FiniteLocallyFreeSheaf.dualFunctor.map
        (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).symm.hom.op := by
    simp only [Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.op_inv, Iso.op_hom]
  have hdualθ : (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (ψ y ≪≫ (φ ((m).obj y)).symm).op).hom =
      FiniteLocallyFreeSheaf.dualFunctor.map (ψ y ≪≫ (φ ((m).obj y)).symm).hom.op := by
    simp only [Functor.mapIso_hom]
    erw [Iso.op_hom]
  have hdualθ' : (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (ψ y' ≪≫ (φ ((m).obj y')).symm).op).hom =
      FiniteLocallyFreeSheaf.dualFunctor.map (ψ y' ≪≫ (φ ((m).obj y')).symm).hom.op := by
    simp only [Functor.mapIso_hom]
    erw [Iso.op_hom]
  have hdualSymmG : (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (stackProjNativeComparison Y.X hY G_et hG_et a).op).symm.hom =
      FiniteLocallyFreeSheaf.dualFunctor.map
        (stackProjNativeComparison Y.X hY G_et hG_et a).symm.hom.op := by
    simp only [Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.op_inv, Iso.op_hom]
  calc (FiniteLocallyFreeSheaf.pullbackComp (𝟙 y'.base) ((m).map a).base).inv.app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual ≫
        (FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).map
          (FiniteLocallyFreeSheaf.pullbackDualIso ((m).map a).base
            (projectiveBundleTestModule hX F_et hF_et
              (projectiveBundlePoint ((m).obj y))) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).op).symm).hom ≫
        ((FiniteLocallyFreeSheaf.pullbackId y'.base).app
            (projectiveBundleTestModule hX F_et hF_et
              (projectiveBundlePoint ((m).obj y'))).dual ≪≫
          FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (ψ y' ≪≫ (φ ((m).obj y')).symm).op).hom
      = eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hX F_et hF_et
                (projectiveBundlePoint ((m).obj y))).dual) (Category.id_comp _)) ≫
        (((FiniteLocallyFreeSheaf.pullbackDualIso ((m).map a).base
            (projectiveBundleTestModule hX F_et hF_et
              (projectiveBundlePoint ((m).obj y)))).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).symm.hom.op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (ψ y' ≪≫ (φ ((m).obj y')).symm).hom.op) := by
        simp only [Iso.trans_hom]
        erw [NatTrans.naturality_assoc]
        simp only [Functor.id_map]
        rw [← Category.assoc, finiteLocallyFree_pullbackComp_inv_id_app, hdualSymm,
          hdualθ', Iso.trans_hom]
    _ = eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hX F_et hF_et
                (projectiveBundlePoint ((m).obj y))).dual) (Category.id_comp _)) ≫
        (((FiniteLocallyFreeSheaf.pullbackDualIso ((m).map a).base
            (projectiveBundleTestModule hX F_et hF_et
              (projectiveBundlePoint ((m).obj y)))).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback a.base).map
              (ψ y ≪≫ (φ ((m).obj y)).symm).hom).op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (stackProjNativeComparison Y.X hY G_et hG_et a).symm.hom.op) := by
        rw [Category.assoc, hθdual]
        conv_lhs => arg 2; rw [← Category.assoc]
    _ = eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hX F_et hF_et
                (projectiveBundlePoint ((m).obj y))).dual) (Category.id_comp _)) ≫
        ((FiniteLocallyFreeSheaf.pullback a.base).map
            (FiniteLocallyFreeSheaf.dualFunctor.map
              (ψ y ≪≫ (φ ((m).obj y)).symm).hom.op) ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso a.base
              (projectiveBundleTestModule hY G_et hG_et
                (projectiveBundlePoint y))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (stackProjNativeComparison Y.X hY G_et hG_et a).symm.hom.op)) := by
        exact congrArg (fun f => eqToHom (congrArg
            (fun g : y'.base ⟶ y.base => (FiniteLocallyFreeSheaf.pullback g).obj
              (projectiveBundleTestModule hX F_et hF_et
                (projectiveBundlePoint ((m).obj y))).dual) (Category.id_comp _)) ≫ f)
          (by rw [hnat, Category.assoc])
    _ = (FiniteLocallyFreeSheaf.pullbackComp a.base (𝟙 y.base)).inv.app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map
          ((FiniteLocallyFreeSheaf.pullbackId y.base).app
            (projectiveBundleTestModule hX F_et hF_et
              (projectiveBundlePoint ((m).obj y))).dual ≪≫
            FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (ψ y ≪≫ (φ ((m).obj y)).symm).op).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso a.base
          (EG y) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackProjNativeComparison Y.X hY G_et hG_et a).op).symm).hom := by
        symm
        rw [Iso.trans_hom, hdualθ, Functor.map_comp, Iso.trans_hom, Iso.trans_hom,
          hdualSymmG, Category.assoc]
        conv_lhs => rw [← Category.assoc]
        erw [finiteLocallyFree_pullbackComp_inv_map_pullbackId_app]

theorem projectiveBundleTestNativePullback_coreModules
    (φ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hX F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x)
    (ψ : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y) ≅ (G).pullback y)
    (hφ : ∀ {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison X.X hX F_et hF_et a ≪≫ φ x' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φ x) ≪≫ stackFiniteLocallyFree_trans F a)
    (hψ : ∀ {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y.X hY G_et hG_et a ≪≫ ψ y' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (ψ y) ≪≫ stackFiniteLocallyFree_trans G a)
    {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y)
    (hcoreFLF :    (FiniteLocallyFreeSheaf.pullbackComp (𝟙 y'.base) ((m).map a).base).inv.app
        (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint ((m).obj y))).dual ≫
      (FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).map
        (FiniteLocallyFreeSheaf.pullbackDualIso ((m).map a).base
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).op).symm).hom ≫
      ((FiniteLocallyFreeSheaf.pullbackId y'.base).app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y'))).dual ≪≫
        FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (ψ y' ≪≫ (φ ((m).obj y')).symm).op).hom =
    (FiniteLocallyFreeSheaf.pullbackComp a.base (𝟙 y.base)).inv.app
        (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint ((m).obj y))).dual ≫
      (FiniteLocallyFreeSheaf.pullback a.base).map
        ((FiniteLocallyFreeSheaf.pullbackId y.base).app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual ≪≫
          FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (ψ y ≪≫ (φ ((m).obj y)).symm).op).hom ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso a.base
        (projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY G_et hG_et a).op).symm).hom) :
      (Scheme.Modules.pullbackComp (𝟙 y'.base) ((m).map a).base).inv.app
          (projectiveBundleTestDual hX F_et hF_et ((m).obj y)).obj ≫
        (Scheme.Modules.pullback (𝟙 y'.base)).map
          (projectiveBundleTestDualIso hX F_et hF_et ((m).map a)).hom ≫
        (((Scheme.Modules.pullbackId y'.base).app _ ≪≫
          (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (ψ y' ≪≫ (φ ((m).obj y')).symm).op)).hom) =
      (Scheme.Modules.pullbackComp a.base (𝟙 y.base)).inv.app
          (projectiveBundleTestDual hX F_et hF_et ((m).obj y)).obj ≫
        (Scheme.Modules.pullback a.base).map
          (((Scheme.Modules.pullbackId y.base).app _ ≪≫
            (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (ψ y ≪≫ (φ ((m).obj y)).symm).op)).hom) ≫
        (projectiveBundleTestDualIso hY G_et hG_et a).hom := by
  have hdualIsoF : projectiveBundleTestDualIso hX F_et hF_et ((m).map a) =
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ((m).map a).base
        (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint ((m).obj y))).dual)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso ((m).map a).base
            (projectiveBundleTestModule hX F_et hF_et
              (projectiveBundlePoint ((m).obj y))) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).op).symm) := rfl
  have hdualIsoG : projectiveBundleTestDualIso hY G_et hG_et a =
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (projectiveBundleTestModule hY G_et hG_et
          (projectiveBundlePoint y)).dual)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso a.base
            (projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y)) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackProjNativeComparison Y.X hY G_et hG_et a).op).symm) := rfl
  have h := congrArg (fun f => f.hom) hcoreFLF
  have hmoveL : (((FiniteLocallyFreeSheaf.pullbackComp (𝟙 y'.base) ((m).map a).base).inv.app
        (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint ((m).obj y))).dual ≫
      (FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).map
        (FiniteLocallyFreeSheaf.pullbackDualIso ((m).map a).base
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).op).symm).hom ≫
      ((FiniteLocallyFreeSheaf.pullbackId y'.base).app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y'))).dual ≪≫
        FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (ψ y' ≪≫ (φ ((m).obj y')).symm).op).hom).hom) ≍
        (Scheme.Modules.pullbackComp (𝟙 y'.base) ((m).map a).base).inv.app
          (projectiveBundleTestDual hX F_et hF_et ((m).obj y)).obj ≫
        (Scheme.Modules.pullback (𝟙 y'.base)).map
          (projectiveBundleTestDualIso hX F_et hF_et ((m).map a)).hom ≫
        (((Scheme.Modules.pullbackId y'.base).app
              ((projectiveBundleTestModule hX F_et hF_et
                (projectiveBundlePoint ((m).obj y'))).dual).obj ≪≫
          (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (ψ y' ≪≫ (φ ((m).obj y')).symm).op)).hom) := by
    set_option backward.isDefEq.respectTransparency false in
    simp only [hdualIsoF, hdualIsoG, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Iso.trans_hom, Iso.symm_hom, Iso.op_inv,
      Iso.op_hom, Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.hom, eqToIso.inv,
      FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Functor.map_comp,
      eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.assoc]
    generalize ha : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
        (𝟙 y'.base ≫ ((m).map a).base)
        ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual) = ha
    generalize hb : (show (Scheme.Modules.pullback ((m).map a).base ⋙
          Scheme.Modules.pullback (𝟙 y'.base)).obj
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual).obj =
        ((FiniteLocallyFreeSheaf.pullback ((m).map a).base ⋙
          FiniteLocallyFreeSheaf.pullback (𝟙 y'.base)).obj
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)).obj from
          (congrArg (Scheme.Modules.pullback (𝟙 y'.base)).obj
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj ((m).map a).base
              ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)).symm).trans
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base)
              ((FiniteLocallyFreeSheaf.pullback ((m).map a).base).obj
                ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual))).symm) = hb
    generalize hc : congrArg (Scheme.Modules.pullback (𝟙 y'.base)).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj ((m).map a).base
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)).symm = hc
    generalize hd : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base)
        ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y'))).dual) = hd
    generalize he : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base)
        ((FiniteLocallyFreeSheaf.pullback ((m).map a).base).obj
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)) = he
    generalize hf : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y'.base)
        ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y'))).dual)).symm = hf
    cases ha
    cases hb
    cases hc
    cases hd
    cases he
    cases hf
    have hself : ∀ {X : y'.base.Modules} (h : X = X), eqToHom h = 𝟙 X := by
      intro X h
      cases h
      rfl
    simp only [ObjectProperty.ι_map, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, eqToHom_map, hself,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, NatTrans.naturality,
      Category.assoc, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.op_inv, Iso.op_hom, ObjectProperty.FullSubcategory.comp_hom]
    have hId : ((FiniteLocallyFreeSheaf.pullbackId y'.base).hom.app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y'))).dual).hom ≍
        (Scheme.Modules.pullbackId y'.base).hom.app
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y'))).dual).obj := by
      rw [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
      exact eqToHom_comp_heq _ _
    refine HEq.trans (eqToHom_comp_heq _ _) ?_
    exact heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl
      (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl
        ((eqToHom_comp_heq _ _).trans
          (heq_comp (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) rfl rfl hId HEq.rfl)))))
  have hmoveR : (((FiniteLocallyFreeSheaf.pullbackComp a.base (𝟙 y.base)).inv.app
        (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint ((m).obj y))).dual ≫
      (FiniteLocallyFreeSheaf.pullback a.base).map
        ((FiniteLocallyFreeSheaf.pullbackId y.base).app
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual ≪≫
          FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (ψ y ≪≫ (φ ((m).obj y)).symm).op).hom ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso a.base
        (projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjNativeComparison Y.X hY G_et hG_et a).op).symm).hom).hom) ≍
        (Scheme.Modules.pullbackComp a.base (𝟙 y.base)).inv.app
          (projectiveBundleTestDual hX F_et hF_et ((m).obj y)).obj ≫
        (Scheme.Modules.pullback a.base).map
          (((Scheme.Modules.pullbackId y.base).app
              ((projectiveBundleTestModule hX F_et hF_et
                (projectiveBundlePoint ((m).obj y))).dual).obj ≪≫
            (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (ψ y ≪≫ (φ ((m).obj y)).symm).op)).hom) ≫
        (projectiveBundleTestDualIso hY G_et hG_et a).hom := by
    set_option backward.isDefEq.respectTransparency false in
    simp only [hdualIsoF, hdualIsoG, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Iso.trans_hom, Iso.symm_hom, Iso.op_inv,
      Iso.op_hom, Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.hom, eqToIso.inv,
      FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Functor.map_comp,
      eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.assoc]
    generalize ha : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
        (a.base ≫ 𝟙 y.base)
        ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual) = ha
    generalize hb : (show (Scheme.Modules.pullback (𝟙 y.base) ⋙
          Scheme.Modules.pullback a.base).obj
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual).obj =
        ((FiniteLocallyFreeSheaf.pullback (𝟙 y.base) ⋙
          FiniteLocallyFreeSheaf.pullback a.base).obj
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)).obj from
          (congrArg (Scheme.Modules.pullback a.base).obj
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base)
              ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)).symm).trans
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj a.base
              ((FiniteLocallyFreeSheaf.pullback (𝟙 y.base)).obj
                ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual))).symm) = hb
    generalize hc : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)).symm = hc
    generalize hd : congrArg (Scheme.Modules.pullback a.base).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base)
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)) = hd
    generalize he : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        ((FiniteLocallyFreeSheaf.pullback (𝟙 y.base)).obj
          ((projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y))).dual)) = he
    cases ha
    cases hb
    cases hc
    cases hd
    cases he
    have hself : ∀ {X : y'.base.Modules} (h : X = X), eqToHom h = 𝟙 X := by
      intro X h
      cases h
      rfl
    simp only [ObjectProperty.ι_map, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, eqToHom_map, hself,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, NatTrans.naturality,
      Category.assoc, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.op_inv, Iso.op_hom, ObjectProperty.FullSubcategory.comp_hom]
    have hmapId : (Scheme.Modules.pullback a.base).map
          ((FiniteLocallyFreeSheaf.pullbackId y.base).hom.app
            (projectiveBundleTestModule hX F_et hF_et
              (projectiveBundlePoint ((m).obj y))).dual).hom ≍
        (Scheme.Modules.pullback a.base).map
          ((Scheme.Modules.pullbackId y.base).hom.app
            ((projectiveBundleTestModule hX F_et hF_et
              (projectiveBundlePoint ((m).obj y))).dual).obj) := by
      rw [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Functor.map_comp, eqToHom_map]
      exact eqToHom_comp_heq _ _
    refine HEq.trans (eqToHom_comp_heq _ _) ?_
    exact heq_comp rfl rfl rfl HEq.rfl
      ((eqToHom_comp_heq _ _).trans
        (heq_comp (congrArg (Scheme.Modules.pullback a.base).obj
            (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base) _)) rfl rfl hmapId
          (heq_comp rfl rfl rfl HEq.rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))))
  exact eq_of_heq (hmoveL.symm.trans ((heq_of_eq h).trans hmoveR))


set_option backward.isDefEq.respectTransparency false in
/-- The canonical projective maps over the identities of the test schemes
commute with the projective-bundle maps for restrictions. The compatible
native module identifications use the same Cartesian modules before and
after pulling back along p. -/
@[blueprint "projective_bundle_test_native_pullback_restriction"]
theorem projectiveBundleTestNativePullback_restriction
    (φ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hX F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x)
    (ψ : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y) ≅ (G).pullback y)
    (hφ : ∀ {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison X.X hX F_et hF_et a ≪≫ φ x' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φ x) ≪≫ stackFiniteLocallyFree_trans F a)
    (hψ : ∀ {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y.X hY G_et hG_et a ≪≫ ψ y' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (ψ y) ≪≫ stackFiniteLocallyFree_trans G a)
    {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y) :
    let e (z : Y.X.toSchPseudofunctor.CoGrothendieck) :=
      projectiveBundleTestPullbackPoint p.left hY hX G_et F_et hG_et hF_et z
        (ψ z ≪≫ (φ ((m).obj z)).symm)
    (e y').val.hom ≫ (projectiveBundleTestFun hX F_et hF_et).map ((m).map a) =
      (projectiveBundleTestFun hY G_et hG_et).map a ≫ (e y).val.hom := by
  intro e
  -- The comparison isomorphisms `θ z = ψ z ≪≫ (φ (m.obj z)).symm` are compatible
  -- with the native comparisons along arrows.
  have hθcomp : ∀ {z' z : Y.X.toSchPseudofunctor.CoGrothendieck} (b : z' ⟶ z),
      (FiniteLocallyFreeSheaf.pullback b.base).mapIso (ψ z ≪≫ (φ ((m).obj z)).symm) ≪≫
          stackProjNativeComparison X.X hX F_et hF_et ((m).map b) =
        stackProjNativeComparison Y.X hY G_et hG_et b ≪≫
          (ψ z' ≪≫ (φ ((m).obj z')).symm) := by
    intro z' z b
    have h1 : stackProjNativeComparison X.X hX F_et hF_et ((m).map b) ≪≫
          φ ((m).obj z') =
        (FiniteLocallyFreeSheaf.pullback b.base).mapIso (φ ((m).obj z)) ≪≫
          stackFiniteLocallyFree_trans F ((m).map b) := hφ ((m).map b)
    have h2 := hψ b
    rw [stackFiniteLocallyFree_trans_pullback p.left F b] at h2
    have h1' : (FiniteLocallyFreeSheaf.pullback b.base).mapIso
          (φ ((m).obj z)).symm ≪≫
          stackProjNativeComparison X.X hX F_et hF_et ((m).map b) =
        stackFiniteLocallyFree_trans F ((m).map b) ≪≫ (φ ((m).obj z')).symm := by
      have h := congrArg (fun i =>
        (FiniteLocallyFreeSheaf.pullback b.base).mapIso (φ ((m).obj z)).symm ≪≫ i ≪≫
          (φ ((m).obj z')).symm) h1
      have hcancel1 : (φ ((m).obj z)).symm ≪≫ φ ((m).obj z) = Iso.refl _ :=
        Iso.ext (Iso.inv_hom_id _)
      have hcancel2 : φ ((m).obj z') ≪≫ (φ ((m).obj z')).symm = Iso.refl _ :=
        Iso.ext (Iso.hom_inv_id _)
      simp only [Iso.trans_assoc, hcancel2, Iso.trans_refl] at h
      simp only [← Iso.trans_assoc, ← Functor.mapIso_trans, hcancel1,
        Functor.mapIso_refl, Iso.refl_trans] at h
      exact h
    have h2' : (FiniteLocallyFreeSheaf.pullback b.base).mapIso (ψ z) ≪≫
          stackFiniteLocallyFree_trans F ((m).map b) =
        stackProjNativeComparison Y.X hY G_et hG_et b ≪≫ ψ z' := h2.symm
    calc (FiniteLocallyFreeSheaf.pullback b.base).mapIso (ψ z ≪≫ (φ ((m).obj z)).symm) ≪≫
            stackProjNativeComparison X.X hX F_et hF_et ((m).map b)
        = ((FiniteLocallyFreeSheaf.pullback b.base).mapIso (ψ z) ≪≫
            (FiniteLocallyFreeSheaf.pullback b.base).mapIso (φ ((m).obj z)).symm) ≪≫
          stackProjNativeComparison X.X hX F_et hF_et ((m).map b) := by
          rw [Functor.mapIso_trans]
      _ = (FiniteLocallyFreeSheaf.pullback b.base).mapIso (ψ z) ≪≫
            (stackFiniteLocallyFree_trans F ((m).map b) ≪≫ (φ ((m).obj z')).symm) := by
          rw [Iso.trans_assoc, h1']
      _ = ((FiniteLocallyFreeSheaf.pullback b.base).mapIso (ψ z) ≪≫
            stackFiniteLocallyFree_trans F ((m).map b)) ≪≫ (φ ((m).obj z')).symm :=
          (Iso.trans_assoc _ _ _).symm
      _ = (stackProjNativeComparison Y.X hY G_et hG_et b ≪≫ ψ z') ≪≫
            (φ ((m).obj z')).symm := by rw [h2']
      _ = stackProjNativeComparison Y.X hY G_et hG_et b ≪≫
            (ψ z' ≪≫ (φ ((m).obj z')).symm) := Iso.trans_assoc _ _ _
  -- The hom form of the compatibility, inverted on the native comparisons.
  have hθinv : (ψ y' ≪≫ (φ ((m).obj y')).symm).hom ≫
        (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).symm.hom =
      (stackProjNativeComparison Y.X hY G_et hG_et a).symm.hom ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (ψ y ≪≫ (φ ((m).obj y)).symm).hom := by
    apply ObjectProperty.hom_ext
    have hhF : (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).hom.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (projectiveBundleTestModule hX F_et hF_et
            (projectiveBundlePoint ((m).obj y)))) ≫
        (projectiveBundleNativeComparison hX F_et hF_et ((m).map a)).hom :=
      stackProjNativeComparison_hom_hom X.X hX F_et hF_et ((m).map a)
    have hh := congrArg (fun i => i.hom.hom) (hθcomp a)
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, hhF,
      stackProjNativeComparison_hom_hom, ObjectProperty.FullSubcategory.comp_hom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc] at hh
    simp only [ObjectProperty.FullSubcategory.comp_hom, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, FiniteLocallyFreeSheaf.pullback_map_hom, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.assoc]
    haveI : Mono (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).hom.hom :=
      IsIso.mono_of_iso _
    have hcancelF : (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).inv.hom ≫
        (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).hom.hom = 𝟙 _ := by
      have h := congrArg (fun f => f.hom)
        (Iso.inv_hom_id (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)))
      simpa using h
    have hcancelG : (stackProjNativeComparison Y.X hY G_et hG_et a).inv.hom ≫
        (stackProjNativeComparison Y.X hY G_et hG_et a).hom.hom = 𝟙 _ := by
      have h := congrArg (fun f => f.hom)
        (Iso.inv_hom_id (stackProjNativeComparison Y.X hY G_et hG_et a))
      simpa using h
    apply (cancel_mono
      (stackProjNativeComparison X.X hX F_et hF_et ((m).map a)).hom.hom).mp
    simp only [Category.assoc, hcancelF, Category.comp_id]
    simp only [hhF, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [hh]
    conv_rhs => arg 2; rw [← Category.assoc]
    erw [← stackProjNativeComparison_hom_hom]
    simp only [← Category.assoc, hcancelG, Category.id_comp]
  have hcoreFLF := projectiveBundleTestNativePullback_coreFLF (X := X) (Y := Y) (hX := hX) (hY := hY) (p := p) (F := F) (hF := hF) φ ψ a hθinv
  have hcore := projectiveBundleTestNativePullback_coreModules (X := X) (Y := Y) (hX := hX) (hY := hY) (p := p) (F := F) (hF := hF) φ ψ hφ hψ a hcoreFLF
  -- Assemble by composing projective-bundle maps on both sides.
  have htestMapF : ∀ {z' z : X.X.toSchPseudofunctor.CoGrothendieck} (b : z' ⟶ z),
      projectiveBundleTestMap hX F_et hF_et b =
        @Scheme.Modules.projectiveBundleMap.{u} z.base z'.base b.base
          (projectiveBundleTestDual hX F_et hF_et z).obj
          (projectiveBundleTestDual hX F_et hF_et z').obj
          (projectiveBundleTestDual_quasiCoherent hX F_et hF_et z)
          (projectiveBundleTestDual_quasiCoherent hX F_et hF_et z')
          (projectiveBundleTestDualIso hX F_et hF_et b).hom
          (IsIso.epi_of_iso _) := fun b => rfl
  have htestMapG : ∀ {z' z : Y.X.toSchPseudofunctor.CoGrothendieck} (b : z' ⟶ z),
      projectiveBundleTestMap hY G_et hG_et b =
        @Scheme.Modules.projectiveBundleMap.{u} z.base z'.base b.base
          (projectiveBundleTestDual hY G_et hG_et z).obj
          (projectiveBundleTestDual hY G_et hG_et z').obj
          (projectiveBundleTestDual_quasiCoherent hY G_et hG_et z)
          (projectiveBundleTestDual_quasiCoherent hY G_et hG_et z')
          (projectiveBundleTestDualIso hY G_et hG_et b).hom
          (IsIso.epi_of_iso _) := fun b => rfl
  have he : ∀ z, e z = projectiveBundleTestPullbackPoint p.left hY hX G_et F_et
      hG_et hF_et z (ψ z ≪≫ (φ ((m).obj z)).symm) := fun z => rfl
  have hL : (e y').val.hom ≫ (projectiveBundleTestFun hX F_et hF_et).map ((m).map a) =
      @Scheme.Modules.projectiveBundleMap.{u} y.base y'.base
        ((𝟙 y'.base) ≫ ((m).map a).base)
        (projectiveBundleTestDual hX F_et hF_et ((m).obj y)).obj
        (projectiveBundleTestDual hY G_et hG_et y').obj
        (projectiveBundleTestDual_quasiCoherent hX F_et hF_et _)
        (projectiveBundleTestDual_quasiCoherent hY G_et hG_et y')
        ((Scheme.Modules.pullbackComp (𝟙 y'.base) ((m).map a).base).inv.app _ ≫
          (Scheme.Modules.pullback (𝟙 y'.base)).map
            (projectiveBundleTestDualIso hX F_et hF_et ((m).map a)).hom ≫
          (((Scheme.Modules.pullbackId y'.base).app _ ≪≫
            (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (ψ y' ≪≫ (φ ((m).obj y')).symm).op)).hom)) (by
          haveI : Epi (projectiveBundleTestDualIso hX F_et hF_et ((m).map a)).hom :=
            IsIso.epi_of_iso _
          haveI : Epi (((Scheme.Modules.pullbackId y'.base).app _ ≪≫
              (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (ψ y' ≪≫ (φ ((m).obj y')).symm).op)).hom) := IsIso.epi_of_iso _
          infer_instance) := by
    haveI : Epi (projectiveBundleTestDualIso hX F_et hF_et ((m).map a)).hom :=
      IsIso.epi_of_iso _
    haveI : Epi (((Scheme.Modules.pullbackId y'.base).app _ ≪≫
        (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (ψ y' ≪≫ (φ ((m).obj y')).symm).op)).hom) := IsIso.epi_of_iso _
    show (e y').val.hom ≫ projectiveBundleTestMap hX F_et hF_et ((m).map a) = _
    rw [he y', projectiveBundleTestPullbackPoint_val_hom, htestMapF]
    exact projectiveBundleMap_comp_pullback_universe (𝟙 y'.base) ((m).map a).base _ _ _
      _ _
  have hR : (projectiveBundleTestFun hY G_et hG_et).map a ≫ (e y).val.hom =
      @Scheme.Modules.projectiveBundleMap.{u} y.base y'.base
        (a.base ≫ (𝟙 y.base))
        (projectiveBundleTestDual hX F_et hF_et ((m).obj y)).obj
        (projectiveBundleTestDual hY G_et hG_et y').obj
        (projectiveBundleTestDual_quasiCoherent hX F_et hF_et _)
        (projectiveBundleTestDual_quasiCoherent hY G_et hG_et y')
        ((Scheme.Modules.pullbackComp a.base (𝟙 y.base)).inv.app _ ≫
          (Scheme.Modules.pullback a.base).map
            (((Scheme.Modules.pullbackId y.base).app _ ≪≫
              (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (ψ y ≪≫ (φ ((m).obj y)).symm).op)).hom) ≫
          (projectiveBundleTestDualIso hY G_et hG_et a).hom) (by
          haveI : Epi (projectiveBundleTestDualIso hY G_et hG_et a).hom :=
            IsIso.epi_of_iso _
          haveI : Epi (((Scheme.Modules.pullbackId y.base).app _ ≪≫
              (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (ψ y ≪≫ (φ ((m).obj y)).symm).op)).hom) := IsIso.epi_of_iso _
          infer_instance) := by
    haveI : Epi (projectiveBundleTestDualIso hY G_et hG_et a).hom :=
      IsIso.epi_of_iso _
    haveI : Epi (((Scheme.Modules.pullbackId y.base).app _ ≪≫
        (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (ψ y ≪≫ (φ ((m).obj y)).symm).op)).hom) := IsIso.epi_of_iso _
    show projectiveBundleTestMap hY G_et hG_et a ≫ (e y).val.hom = _
    rw [he y, projectiveBundleTestPullbackPoint_val_hom, htestMapG]
    exact projectiveBundleMap_comp_pullback_universe a.base (𝟙 y.base) _ _ _ _ _
  rw [hL, hR]
  have hfg : a.base ≫ 𝟙 y.base = 𝟙 y'.base ≫ ((m).map a).base := by
    simp only [Category.comp_id, Category.id_comp, Pseudofunctor.CoGrothendieck.map_map_base]
  have key : ∀ {A B : y'.base.Modules} (h : A = B) {F' : y'.base.Modules}
      {t : B ⟶ F'} {s : A ⟶ F'}, t ≍ s → eqToHom h ≫ t = s := by
    intro A B h F' t s hts
    cases h
    simp only [eqToHom_refl, Category.id_comp]
    exact eq_of_heq hts
  refine projectiveBundleMap_congr_pullback_universe hfg _ _ ?_
  show eqToHom (congrArg (fun t => (Scheme.Modules.pullback t).obj
      (projectiveBundleTestDual hX F_et hF_et ((m).obj y)).obj) hfg) ≫ _ = _
  exact key _ (heq_of_eq hcore)

/-- The explicit canonical isomorphism of projective-bundle section presheaves over the
pullback map of test objects, induced by the compatible test-module comparisons. -/
def projectiveBundleNativePullbackSections_isoData :
    stackProjectiveBundleSections hY G_et hG_et ≅
      (m).op ⋙ stackProjectiveBundleSections hX F_et hF_et := by
  let φ := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF
  let ψ := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY G hG_rank
  have hφ : ∀ {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison X.X hX F_et hF_et a ≪≫ φ x' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φ x) ≪≫
          stackFiniteLocallyFree_trans F a :=
    fun a => stackProjectiveBundle_testModuleIsoPullbackCompatible_trans X hX F hF a
  have hψ : ∀ {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y.X hY G_et hG_et a ≪≫ ψ y' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (ψ y) ≪≫
          stackFiniteLocallyFree_trans G a :=
    fun a => stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY G hG_rank a
  let e (y : Y.X.toSchPseudofunctor.CoGrothendieck) :=
    projectiveBundleTestPullbackPoint p.left hY hX G_et F_et hG_et hF_et y
      (ψ y ≪≫ (φ ((m).obj y)).symm)
  let π := projectiveBundleTestπ hY G_et hG_et
  let σ := projectiveBundleTestπ hX F_et hF_et
  exact cartesianSchemeSections_isoOfPointwise m
    (P := projectiveBundleTestFun hY G_et hG_et) (Q := projectiveBundleTestFun hX F_et hF_et)
    (B := Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor) π σ
    (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY G_et hG_et a)
    (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hX F_et hF_et a)
    (fun y => (e y).val) (fun y => (e y).property)
    (fun {y' y} a => projectiveBundleTestNativePullback_restriction X Y hX hY p F hF φ ψ hφ hψ a)

/-- Pullback of a Cartesian finite locally free module identifies the presheaves
of projective-bundle sections over the pullback map of test objects. -/
@[blueprint "projective_bundle_native_pullback_sections_iso"]
theorem projectiveBundleNativePullbackSections_iso :
    Nonempty (stackProjectiveBundleSections hY G_et hG_et ≅
      (m).op ⋙ stackProjectiveBundleSections hX F_et hF_et) :=
  ⟨projectiveBundleNativePullbackSections_isoData X Y hX hY p F hF⟩

/-- The pullback sections isomorphism, with chosen compatible frame isomorphisms
`φ` and `ψ` and the pointwise formula for its values on sections: the transferred
section is the original section composed with the underlying projective-bundle
isomorphism of the test pullback point. -/
theorem projectiveBundleNativePullbackSections_iso_formula :
    ∃ (φ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
        projectiveBundleTestModule hX F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x)
      (ψ : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
        projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y) ≅ (G).pullback y)
      (hφ : ∀ {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
        stackProjNativeComparison X.X hX F_et hF_et a ≪≫ φ x' =
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φ x) ≪≫
            stackFiniteLocallyFree_trans F a)
      (hψ : ∀ {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
        stackProjNativeComparison Y.X hY G_et hG_et a ≪≫ ψ y' =
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (ψ y) ≪≫
            stackFiniteLocallyFree_trans G a)
      (α : stackProjectiveBundleSections hY G_et hG_et ≅
        (m).op ⋙ stackProjectiveBundleSections hX F_et hF_et),
      ∀ (y : Y.X.toSchPseudofunctor.CoGrothendieck)
        (s : (stackProjectiveBundleSections hY G_et hG_et).obj (op y)),
        (α.hom.app (op y) s).val =
          s.val ≫ (projectiveBundleTestPullbackPoint p.left hY hX G_et F_et hG_et hF_et y
            (ψ y ≪≫ (φ ((m).obj y)).symm)).val.hom := by
  obtain ⟨φ, -, hφ⟩ := stackProjectiveBundle_testModuleIsoPullback_compatible_exists X hX F hF
  obtain ⟨ψ, -, hψ⟩ := stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY G hG_rank
  let e (y : Y.X.toSchPseudofunctor.CoGrothendieck) :=
    projectiveBundleTestPullbackPoint p.left hY hX G_et F_et hG_et hF_et y
      (ψ y ≪≫ (φ ((m).obj y)).symm)
  refine ⟨φ, ψ, hφ, hψ, ?_, ?_⟩
  · exact cartesianSchemeSectionsIso_of_pointwise m
      (P := projectiveBundleTestFun hY G_et hG_et) (Q := projectiveBundleTestFun hX F_et hF_et)
      (B := Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY G_et hG_et) (projectiveBundleTestπ hX F_et hF_et)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY G_et hG_et a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hX F_et hF_et a)
      (fun y => (e y).val) (fun y => (e y).property)
      (fun {y' y} a => projectiveBundleTestNativePullback_restriction X Y hX hY p F hF φ ψ hφ hψ a)
  · intro y s
    simp only [cartesianSchemeSectionsIso_of_pointwise_hom_app_val]
    rfl

/-- The pullback sections isomorphism built from the canonical compatible test-module
isomorphisms, with its pointwise formula: the transferred section is the original
section composed with the underlying projective-bundle isomorphism of the test pullback
point for the composite of the canonical isomorphisms. -/
@[blueprint "projective_bundle_native_pullback_sections_iso_formula_canonical"]
theorem projectiveBundleNativePullbackSections_iso_formula_canonical :
    ∃ (α : stackProjectiveBundleSections hY G_et hG_et ≅
        (m).op ⋙ stackProjectiveBundleSections hX F_et hF_et),
      ∀ (y : Y.X.toSchPseudofunctor.CoGrothendieck)
        (s : (stackProjectiveBundleSections hY G_et hG_et).obj (op y)),
        (α.hom.app (op y) s).val =
          s.val ≫ (projectiveBundleTestPullbackPoint p.left hY hX G_et F_et hG_et hF_et y
            (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY G hG_rank y ≪≫
              (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF
                ((m).obj y)).symm)).val.hom := by
  let φ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hX F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x :=
    fun x => stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
  let ψ : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY G_et hG_et (projectiveBundlePoint y) ≅ (G).pullback y :=
    fun y => stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY G hG_rank y
  have hφ : ∀ {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison X.X hX F_et hF_et a ≪≫ φ x' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φ x) ≪≫
          stackFiniteLocallyFree_trans F a :=
    fun a => stackProjectiveBundle_testModuleIsoPullbackCompatible_trans X hX F hF a
  have hψ : ∀ {y' y : Y.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y.X hY G_et hG_et a ≪≫ ψ y' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (ψ y) ≪≫
          stackFiniteLocallyFree_trans G a :=
    fun a => stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY G hG_rank a
  let e (y : Y.X.toSchPseudofunctor.CoGrothendieck) :=
    projectiveBundleTestPullbackPoint p.left hY hX G_et F_et hG_et hF_et y
      (ψ y ≪≫ (φ ((m).obj y)).symm)
  refine ⟨?_, ?_⟩
  · exact cartesianSchemeSectionsIso_of_pointwise m
      (P := projectiveBundleTestFun hY G_et hG_et) (Q := projectiveBundleTestFun hX F_et hF_et)
      (B := Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY G_et hG_et) (projectiveBundleTestπ hX F_et hF_et)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY G_et hG_et a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hX F_et hF_et a)
      (fun y => (e y).val) (fun y => (e y).property)
      (fun {y' y} a => projectiveBundleTestNativePullback_restriction X Y hX hY p F hF φ ψ hφ hψ a)
  · intro y s
    simp only [cartesianSchemeSectionsIso_of_pointwise_hom_app_val]
    rfl

end NativeProjectivePullback

end HodgeAtoms.Stack
