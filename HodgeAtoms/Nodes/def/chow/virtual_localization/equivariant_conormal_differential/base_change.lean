module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.FunLike.Fintype
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PicardGroup
import TauCeti.RingTheory.Ideal.AssociatedGraded

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- An invertible modification between two morphisms of stacks. -/
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

open Sheaf.RingedToposMorphism in
/-- For a square of Deligne–Mumford stacks filled by an invertible modification
`c : g ≫ i ≅ i' ≫ f`, the map of ring sheaves
`g⁻¹ i⁻¹ O_X ≅ i'⁻¹ f⁻¹ O_X ⟶ i'⁻¹ O_{X'}` on the small étale site of `F'`. -/
@[blueprint "dm_conormal_base_change_ring_map"]
def dmConormalBaseChangeRingMap {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) :
    (Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hF hF').geometric).obj
        (dmConormalAmbientRing i hX hF) ⟶
      dmConormalAmbientRing i' hX' hF' :=
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let rf := inducedEtaleRingedToposMorphism f hX hX'
  let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
  let e : Sheaf.RingedToposMorphism.Iso (ri.comp rg) (rf.comp ri') :=
    Sheaf.RingedToposMorphism.Iso.trans
      (ringedToposIsoSymm (etaleRingedToposCompositionIso i g hX hF hF'))
      (Sheaf.RingedToposMorphism.Iso.trans
        (etaleRingedToposTwoCellIso hX hF' c)
        (etaleRingedToposCompositionIso f i' hX hX' hF'))
  (Sheaf.RingedToposMorphism.squareBaseRingMap ri ri' rf rg e).1

/-- A morphism `g^* C_{F/X} ⟶ C_{F'/X'}` is the conormal base-change map of a square when it is
induced by the map of kernels of the ring map `g⁻¹ i⁻¹ O_X ⟶ i'⁻¹ O_{X'}`: the class of a section
`x` of `K` goes to the class of the section of `K'` whose value in `i'⁻¹ O_{X'}` is the image
of `x`. -/
@[blueprint "is_dm_conormal_base_change"]
def IsDmConormalBaseChange {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f))
    (θ : (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
      dmConormalModule i' hX' hF') : Prop :=
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let t := (dmModulePullbackAdj g hF hF').homEquiv _ _ θ
  ∀ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (a : (rg.geometric.L.obj
      ((presheafToSheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op V'))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V))
    (x' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap).val.obj (op V')),
    dmConormalKernelInclusion i' hX' hF' V' x' =
        cotangentPulledBackRingSections rg.geometric
          (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c) a
          (dmConormalKernelInclusion i hX hF V x) →
      dmEvaluateDirectImage g hF hF' _ a
        (t.val.app (op V) (dmConormalClass i hX hF V x)) =
      dmConormalClass i' hX' hF' V' x'

section

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

private theorem directImage_ext_at_points (g : GeometricMorphism J K)
    (Y : Sheaf K (Type w)) (V : C) (x y : (g.R.obj Y).obj.obj (op V))
    (h : ∀ (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
      evaluateDirectImageSection g p x = evaluateDirectImageSection g p y) : x = y := by
  obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g Y V
  apply e.injective
  apply Sheaf.hom_ext
  ext U p
  exact (he x U.unop p).trans ((h U.unop p).trans (he y U.unop p).symm)

/-- Lift first over each inverse image of a representable, then over the source site. -/
private theorem directImage_lift_at_points (g : GeometricMorphism J K)
    {X : Sheaf J (Type w)} {Y Z : Sheaf K (Type w)}
    (j : Y ⟶ Z) (k : X ⟶ g.R.obj Z) (hinj : ∀ U, Function.Injective (j.hom.app U))
    (h : ∀ V (x : X.obj.obj (op V)) (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
      ∃ y, j.hom.app (op U) y = evaluateDirectImageSection g p (k.hom.app (op V) x)) :
    ∃ l : X ⟶ g.R.obj Y, ∀ V x U (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
      j.hom.app (op U) (evaluateDirectImageSection g p (l.hom.app (op V) x)) =
        evaluateDirectImageSection g p (k.hom.app (op V) x) := by
  have lift : ∀ {E : Type w} [SmallCategory E] {T : GrothendieckTopology E}
      {P Q S : Sheaf T (Type w)} (i : Q ⟶ S) (f : P ⟶ S),
      (∀ U, Function.Injective (i.hom.app U)) →
      (∀ U x, ∃ y, i.hom.app U y = f.hom.app U x) →
      ∃ t : P ⟶ Q, ∀ U x, i.hom.app U (t.hom.app U x) = f.hom.app U x := by
    intro E _ T P Q S i f hi hf
    choose s hs using hf
    refine ⟨⟨{ app := fun U => TypeCat.ofHom (s U), naturality := ?_ }⟩, hs⟩
    intro U W a
    ext x
    apply hi W
    change i.hom.app W (s W (P.obj.map a x)) = i.hom.app W (Q.obj.map a (s U x))
    rw [hs, i.hom.naturality_apply, hs, f.hom.naturality_apply]
  have inj : ∀ V, Function.Injective ((g.R.map j).hom.app V) := by
    intro V x y e
    apply directImage_ext_at_points g Y V.unop
    intro U p
    apply hinj (op U)
    rw [← evaluateDirectImageSection_map, ← evaluateDirectImageSection_map, e]
  have hr : ∀ V x, ∃ y, (g.R.map j).hom.app V y = k.hom.app V x := by
    intro V x
    obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g Z V.unop
    obtain ⟨d, hd⟩ := evaluateDirectImageSection_equiv g Y V.unop
    obtain ⟨t, ht⟩ := lift j (e (k.hom.app V x)) hinj (by
      intro U p
      rw [he _ U.unop]
      exact h V.unop x U.unop p)
    refine ⟨d.symm t, ?_⟩
    apply directImage_ext_at_points g Z V.unop
    intro U p
    rw [evaluateDirectImageSection_map, ← hd, Equiv.apply_symm_apply, ht, he]
  obtain ⟨l, hl⟩ := lift (g.R.map j) k inj hr
  refine ⟨l, ?_⟩
  intro V x U p
  rw [← evaluateDirectImageSection_map, hl]

open MonoidalCategory CartesianMonoidalCategory
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]

private theorem eval_module_operations {B : Sheaf J CommRingCat.{w}}
    {B' : Sheaf K CommRingCat.{w}} (g : Sheaf.RingedToposMorphism B B')
    (M : SheafOfModules.{w} (ringCatSheaf B')) (V : C) (U : D)
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    let ev : ((Sheaf.moduleDirectImage g).obj M).val.obj (op V) → M.val.obj (op U) :=
      fun x => evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p x
    (∀ x y, ev (x + y) = ev x + ev y) ∧
    ∀ (r : (ringCatSheaf B).obj.obj (op V)) x,
      ev (r • x) = (show (ringCatSheaf B').obj.obj (op U) from
        cotangentPulledBackRingSections g.geometric g.structureMap p r) • ev x := by
  intro ev
  let f := g.geometric
  let : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts f.R := inferInstance
  let : f.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.R
  let X := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M
  have bin : ∀ (A : Sheaf K (Type w)) (m : A ⊗ X ⟶ X)
      (x : (f.R.obj A).obj.obj (op V)) (y : (f.R.obj X).obj.obj (op V)),
      evaluateDirectImageSection f p
        ((Functor.LaxMonoidal.μ f.R A X ≫ f.R.map m).hom.app (op V) (x, y)) =
      m.hom.app (op U) (evaluateDirectImageSection f p x, evaluateDirectImageSection f p y) := by
    intro A m x y
    let z := (Functor.LaxMonoidal.μ f.R A X).hom.app (op V) (x, y)
    have hz : evaluateDirectImageSection (F := A ⊗ X) f p z =
        (evaluateDirectImageSection f p x, evaluateDirectImageSection f p y) := by
      apply Prod.ext
      · have hx : (f.R.map (fst A X)).hom.app (op V) z = x :=
          congrArg (fun q => q.hom.app (op V) (x, y)) (Functor.Monoidal.μ_fst f.R A X)
        exact (evaluateDirectImageSection_map f (fst A X) p z).symm.trans
          (congrArg (evaluateDirectImageSection (F := A) f p) hx)
      · have hy : (f.R.map (snd A X)).hom.app (op V) z = y :=
          congrArg (fun q => q.hom.app (op V) (x, y)) (Functor.Monoidal.μ_snd f.R A X)
        exact (evaluateDirectImageSection_map f (snd A X) p z).symm.trans
          (congrArg (evaluateDirectImageSection (F := X) f p) hy)
    exact (evaluateDirectImageSection_map f m p z).trans (congrArg (m.hom.app (op U)) hz)
  constructor
  · intro x y
    rw [Sheaf.moduleDirectImage_add_app g M (op V) (inferInstance : PreservesFiniteProducts f.R)]
    exact (bin X (Sheaf.moduleSheafAdditiveObject B' M).toAddMonObj.add x y).trans
      (Sheaf.moduleSheafAdditiveObject_add_hom_app_pair B' M (op U) (ev x) (ev y))
  · intro r x
    let S := (sheafCompose K (forget CommRingCat.{w})).obj B'
    let t := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv _ _
      g.structureMap
    let s := t.hom.app (op V) r
    have h₁ := Sheaf.moduleDirectImage_smul_app g M (op V) r x
    have h₂ := Sheaf.moduleDirectImageOverDirectImageRing_smul_app g M (op V) s x
    refine (congrArg ev (h₁.trans h₂)).trans ?_
    refine Eq.trans ?_ (congrArg (fun b : B'.obj.obj (op U) =>
      (show (ringCatSheaf B').obj.obj (op U) from b) • ev x)
        (evaluateDirectImageSection_ring f g.structureMap p r))
    exact (bin S (Sheaf.moduleSheafScalarAction B' M) s x).trans
      (Sheaf.moduleSheafScalarAction_hom_app_pair B' M (op U)
        (evaluateDirectImageSection (F := S) f p s) (ev x))

variable {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
  (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
  (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
  {I : SheafOfModules.{w} (ringCatSheaf A)} {I' : SheafOfModules.{w} (ringCatSheaf A')}
  (j : I ⟶ SheafOfModules.unit (ringCatSheaf A))
  (j' : I' ⟶ SheafOfModules.unit (ringCatSheaf A'))

include comm in
private theorem kernel_directImage_lift
    (hz : ∀ V x, φ.hom.app V (j.val.app V x) = 0)
    (hi : ∀ U, Function.Injective (j'.val.app U))
    (hr : ∀ U (y : A'.obj.obj U), φ'.hom.app U y = 0 → ∃ x, j'.val.app U x = y) :
    ∃ l : (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj I ⟶
        g.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf A') ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj I'),
      ∀ V (x : I.val.obj (op V)) U (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
        j'.val.app (op U) (evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf A') ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj I')
          g.geometric p (l.hom.app (op V) x)) =
        cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) x) := by
  let f := g.geometric
  let t := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv _ _ a
  let Z := (sheafCompose K (forget CommRingCat.{w})).obj A'
  let source := SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let target := SheafOfModules.toSheaf (ringCatSheaf A') ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let k : source.obj I ⟶ f.R.obj Z :=
    source.map j ≫ (sheafCompose J (forget CommRingCat.{w})).map t
  let m : target.obj I' ⟶ Z := target.map j'
  have hk : ∀ V (x : I.val.obj (op V)) U (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
      evaluateDirectImageSection (F := Z) f p (k.hom.app (op V) x) =
      cotangentPulledBackRingSections f a p (j.val.app (op V) x) :=
    fun _ _ _ p => evaluateDirectImageSection_ring f a p _
  obtain ⟨l, hl⟩ := directImage_lift_at_points f m k hi (by
    intro V x U p
    have sq := RingHom.congr_fun
      (cotangentPulledBackRingSections_square f φ φ' a g.structureMap comm p)
      (j.val.app (op V) x)
    obtain ⟨y, hy⟩ := hr (op U) (cotangentPulledBackRingSections f a p (j.val.app (op V) x))
      (sq.trans ((congrArg (cotangentPulledBackRingSections f g.structureMap p)
        (hz (op V) x)).trans (map_zero _)))
    exact ⟨y, hy.trans (hk V x U p).symm⟩)
  exact ⟨l, fun V x U p => (hl V x U p).trans (hk V x U p)⟩

include comm in
private theorem kernel_directImage_class
    (hz : ∀ V x, φ.hom.app V (j.val.app V x) = 0)
    (hi : ∀ U, Function.Injective (j'.val.app U))
    (hr : ∀ U (y : A'.obj.obj U), φ'.hom.app U y = 0 → ∃ x, j'.val.app U x = y)
    (M : SheafOfModules.{w} (ringCatSheaf B'))
    (q : I' ⟶ (SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ')).obj M) :
    ∃! t : I ⟶ (SheafOfModules.restrictScalars.{w}
      ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ)).obj ((Sheaf.moduleDirectImage g).obj M),
      ∀ V (x : I.val.obj (op V)) U (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
          (y : I'.val.obj (op U)),
        j'.val.app (op U) y =
          cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) x) →
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p
          (t.val.app (op V) x) = q.val.app (op U) y := by
  obtain ⟨l, hl⟩ := kernel_directImage_lift φ φ' g a comm j j' hz hi hr
  let f := g.geometric
  let Y := (SheafOfModules.toSheaf (ringCatSheaf A') ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj I'
  let N := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let Q : Y ⟶ N :=
    (SheafOfModules.toSheaf (ringCatSheaf A') ⋙ sheafCompose K (forget AddCommGrpCat.{w})).map q
  let t := l ≫ f.R.map Q
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ
  let P := (SheafOfModules.restrictScalars.{w} ψ).obj ((Sheaf.moduleDirectImage g).obj M)
  let lift (V : C) (U : D) (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : I.val.obj (op V)) : I'.val.obj (op U) :=
    evaluateDirectImageSection (F := Y) f p (l.hom.app (op V) x)
  have spec (V : C) (U : D) (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : I.val.obj (op V)) :
      evaluateDirectImageSection (F := N) f p (t.hom.app (op V) x) =
        q.val.app (op U) (lift V U p x) :=
    evaluateDirectImageSection_map f Q p (l.hom.app (op V) x)
  have lin (V : C) :
      (∀ x y : I.val.obj (op V), t.hom.app (op V) (x + y) =
        (show P.val.obj (op V) from t.hom.app (op V) x) +
        (show P.val.obj (op V) from t.hom.app (op V) y)) ∧
      ∀ (r : (ringCatSheaf A).obj.obj (op V)) (x : I.val.obj (op V)),
        t.hom.app (op V) (r • x) = r • (show P.val.obj (op V) from t.hom.app (op V) x) := by
    constructor
    · intro x y
      apply directImage_ext_at_points f N V
      intro U p
      have e : lift V U p (x + y) = lift V U p x + lift V U p y := by
        apply hi (op U)
        refine (hl V (x + y) U p).trans ?_
        let α := cotangentPulledBackRingSections f a p
        refine (congrArg α ((j.val.app (op V)).hom.map_add x y)).trans ?_
        refine (α.map_add (j.val.app (op V) x) (j.val.app (op V) y)).trans ?_
        exact (congrArg₂ (fun a b : A'.obj.obj (op U) => a + b)
          (hl V x U p).symm (hl V y U p).symm).trans
          ((j'.val.app (op U)).hom.map_add (lift V U p x) (lift V U p y)).symm
      exact (spec V U p (x + y)).trans ((congrArg (q.val.app (op U)) e).trans
        (((q.val.app (op U)).hom.map_add _ _).trans
          ((congrArg₂ (fun a b : M.val.obj (op U) => a + b) (spec V U p x).symm (spec V U p y).symm).trans
            ((eval_module_operations g M V U p).1 (t.hom.app (op V) x) (t.hom.app (op V) y)).symm)))
    · intro r x
      apply directImage_ext_at_points f N V
      intro U p
      let s : (ringCatSheaf A').obj.obj (op U) := cotangentPulledBackRingSections f a p r
      have e : lift V U p (r • x) = s • lift V U p x := by
        apply hi (op U)
        refine (hl V (r • x) U p).trans ?_
        refine (congrArg (cotangentPulledBackRingSections f a p)
          ((j.val.app (op V)).hom.map_smul r x)).trans ?_
        refine Eq.trans ?_ ((j'.val.app (op U)).hom.map_smul s (lift V U p x)).symm
        exact ((cotangentPulledBackRingSections f a p).map_mul r (j.val.app (op V) x)).trans
          (congrArg (fun z : A'.obj.obj (op U) => (show A'.obj.obj (op U) from s) * z) (hl V x U p).symm)
      have es : φ'.hom.app (op U) s =
          cotangentPulledBackRingSections f g.structureMap p (φ.hom.app (op V) r) :=
        RingHom.congr_fun (cotangentPulledBackRingSections_square f φ φ' a g.structureMap comm p) r
      have eq : q.val.app (op U) (s • lift V U p x) =
          (show (ringCatSheaf B').obj.obj (op U) from φ'.hom.app (op U) s) •
            (show M.val.obj (op U) from q.val.app (op U) (lift V U p x)) :=
        (q.val.app (op U)).hom.map_smul s _
      refine (spec V U p (r • x)).trans ((congrArg (q.val.app (op U)) e).trans (eq.trans ?_))
      refine (congrArg₂ (fun (b : B'.obj.obj (op U)) (z : M.val.obj (op U)) =>
        (show (ringCatSheaf B').obj.obj (op U) from b) • z) es (spec V U p x).symm).trans ?_
      exact ((eval_module_operations g M V U p).2 (φ.hom.app (op V) r) (t.hom.app (op V) x)).symm
  let T : I ⟶ P :=
    { val :=
        { app := fun V => ModuleCat.ofHom (X := I.val.obj V) (Y := P.val.obj V)
            { toFun := t.hom.app V
              map_add' := (lin V.unop).1
              map_smul' := (lin V.unop).2 }
          naturality := fun {V W} b => by
            apply ConcreteCategory.hom_ext
            intro x
            exact t.hom.naturality_apply b x } }
  refine ⟨T, ?_, ?_⟩
  · intro V x U p y hy
    have ey : y = lift V U p x := hi (op U) (hy.trans (hl V x U p).symm)
    exact (spec V U p x).trans (congrArg (q.val.app (op U)) ey.symm)
  · intro t' ht'
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    apply directImage_ext_at_points f N V.unop
    intro U p
    exact (ht' V.unop x U p (lift V.unop U p x) (hl V.unop x U p)).trans
      (spec V.unop U p x).symm

end

/-- The conormal base-change map of a square exists and is unique. -/
@[blueprint "dm_conormal_base_change_exists_unique"]
theorem existsUnique_isDmConormalBaseChange {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) :
    ∃! θ : (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
        dmConormalModule i' hX' hF',
      IsDmConormalBaseChange hF hX hF' hX' i f g i' c θ := by
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let rf := inducedEtaleRingedToposMorphism f hX hX'
  let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
  let e : Sheaf.RingedToposMorphism.Iso (ri.comp rg) (rf.comp ri') :=
    Sheaf.RingedToposMorphism.Iso.trans
      (ringedToposIsoSymm (etaleRingedToposCompositionIso i g hX hF hF'))
      (Sheaf.RingedToposMorphism.Iso.trans
        (etaleRingedToposTwoCellIso hX hF' c)
        (etaleRingedToposCompositionIso f i' hX hX' hF'))
  have hcomm : (Sheaf.ringedInverseImage rg.geometric).map ri.structureMap ≫
      rg.structureMap =
      dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c ≫ ri'.structureMap := by
    exact (Sheaf.RingedToposMorphism.squareBaseRingMap ri ri' rf rg e).2
  have hmate : ∀ (θ₁ θ₂ : (dmModulePullback g hF hF').obj
      (dmConormalModule i hX hF) ⟶ dmConormalModule i' hX' hF'),
      (dmModulePullbackAdj g hF hF').homEquiv _ _ θ₁ =
        (dmModulePullbackAdj g hF hF').homEquiv _ _ θ₂ → θ₁ = θ₂ := by
    intro θ₁ θ₂ h
    exact ((dmModulePullbackAdj g hF hF').homEquiv _ _).injective h
  obtain ⟨j, hj, hjker⟩ := dmConormalKernelInclusion_spec i hX hF
  obtain ⟨j', hj', hjker'⟩ := dmConormalKernelInclusion_spec i' hX' hF'
  let M := dmConormalModule i' hX' hF'
  obtain ⟨E, hE⟩ := dmConormalClass_homEquiv i hX hF ((Sheaf.moduleDirectImage rg).obj M)
  obtain ⟨E', hE'⟩ := dmConormalClass_homEquiv i' hX' hF' M
  let adj := (dmModulePullbackAdj g hF hF').homEquiv (dmConormalModule i hX hF) M
  let b := dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c
  obtain ⟨t, ht, uniq⟩ := kernel_directImage_class ri.structureMap ri'.structureMap rg b
    hcomm j j' (fun V => (hjker V).2.1) (fun U => (hjker' U).1)
    (fun U => (hjker' U).2.2) M (E' (𝟙 M))
  let θ := adj.symm (E.symm t)
  have hθ : E (adj θ) = t :=
    (congrArg E (adj.apply_symm_apply (E.symm t))).trans (E.apply_symm_apply t)
  refine ⟨θ, ?_, ?_⟩
  · intro V U p x y hy
    have h := ht V x U p y ((hj' U y).trans
      (hy.trans (congrArg (cotangentPulledBackRingSections rg.geometric b p) (hj V x).symm)))
    rw [← hθ, hE, hE'] at h
    exact (dmEvaluateDirectImage_eq g hF hF' M p _).trans h
  · intro θ' h
    apply hmate
    apply E.injective
    refine Eq.trans (uniq (E (adj θ')) ?_) hθ.symm
    intro V x U p y hy
    have hxy := h V U p x y ((hj' U y).symm.trans
      (hy.trans (congrArg (cotangentPulledBackRingSections rg.geometric b p) (hj V x))))
    rw [hE, hE']
    exact (dmEvaluateDirectImage_eq g hF hF' M p _).symm.trans hxy

/-- The given four arrows and the given invertible modification form a 2-Cartesian square. -/
@[blueprint "two_cartesian_stack_square_with_cell"]
def IsTwoCartesianWithCell {F X F' X' : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) : Prop :=
  ∃ sq : TwoCartesianSquare i f,
    sq.apex = F'.toSchPseudofunctor ∧ HEq sq.fst g ∧ HEq sq.snd i' ∧ HEq sq.comm c

/-- In a 2-Cartesian square of stacks in which `i` is a closed immersion, `i'` is a closed
immersion. -/
@[blueprint "dm_closed_immersion_base_change"]
theorem isClosedImmersion_of_isTwoCartesianWithCell {F X F' X' : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f))
    (hi : IsClosedImmersion i) (hc : IsTwoCartesianWithCell i f g i' c) :
    IsClosedImmersion i' := by
  obtain ⟨sq, hapex, hfst, hsnd, _⟩ := hc
  have hCart : IsTwoCartesian g i' i f := ⟨sq, hapex, hfst, hsnd⟩
  obtain ⟨cellW, hlift⟩ := hCart.exists_lift_isEquivalence
  apply isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} i f g i' cellW)
  let L : StackInGroupoids.Hom F' (twoFibreProductStack i f) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i f g i' cellW
  let sndc : StackInGroupoids.Hom (twoFibreProductStack i f) X' :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i f
  exact IsRepresentableWith.precomp_fiberwiseEquiv L
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff L).2 (fun b => hlift (op b))) sndc
    (twoFibreProductSnd_isRepresentableWith i f hi)

end HodgeAtoms
