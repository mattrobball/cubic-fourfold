module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_locally_surjective_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningLift
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_category_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import StacksFrontier.CategoryTheory.Sites.RingSheafSections
import StacksFrontier.CategoryTheory.Sites.JointlyLocallySurjective
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningMapLift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_locally_surjective

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u







namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)



end RelativeDmCotangentPresentationMap

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

omit [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))] in
/-- Site-level descent for a square-zero kernel: if covering sieves factor
through objects where the componentwise kernel is square-zero, then the
kernel of the structure map is square-zero. Step of `square_zero_etale_kernel`. -/
private theorem cotangentStructureKernelSquareZero_of_coverFactor {P : C → Prop}
    (hcover : ∀ U : C, ∃ S ∈ τ U,
      ∀ ⦃W : C⦄ (f : W ⟶ U), S.arrows f →
        ∃ (V : C) (_ : P V) (g : V ⟶ U) (h : W ⟶ V), f = h ≫ g)
    (hP : ∀ (V : C), P V → ∀ x y : A.obj.obj (op V),
      φ.hom.app (op V) x = 0 → φ.hom.app (op V) y = 0 → x * y = 0) :
    cotangentStructureKernelSquareZero φ := by
  set ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app (ringCatSheaf B) with hψdef
  set u := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ with hudef
  have hψapp : ∀ (V : C) (x : A.obj.obj (op V)),
      u.val.app (op V) x = (φ.hom.app (op V) x : B.obj.obj (op V)) :=
    fun V x => rfl
  have hker : ∀ (V : C) (z : (cotangentKernelInSourceRing φ).val.obj (op V)),
      u.val.app (op V) ((kernel.ι u).val.app (op V) z) = 0 := by
    intro V z
    have hc := congrArg (fun f => f.val.app (op V) z) (kernel.condition u)
    exact hc
  have hnat : ∀ {V U : C} (g : V ⟶ U) (x : A.obj.obj (op U)),
      φ.hom.app (op V) ((A.obj.map g.op) x) =
        (B.obj.map g.op) (φ.hom.app (op U) x) := by
    intro V U g x
    simp
  have hres_mul : ∀ {X Y : C} (k : X ⟶ Y) (x y : A.obj.obj (op Y)),
      (A.obj.map k.op) (x * y) = ((A.obj.map k.op) x) * ((A.obj.map k.op) y) := by
    intro X Y k x y
    exact map_mul _ _ _
  have hres_zero : ∀ {X Y : C} (k : X ⟶ Y),
      (A.obj.map k.op) (0 : A.obj.obj (op Y)) = 0 :=
    fun k => map_zero _
  have hres_comp : ∀ {W V U : C} (h : W ⟶ V) (g : V ⟶ U) (x : A.obj.obj (op U)),
      (A.obj.map (h ≫ g).op) x = (A.obj.map h.op) ((A.obj.map g.op) x) := by
    intro W V U h g x
    simp
  intro U s t
  set a : A.obj.obj (op U) := (kernel.ι u).val.app (op U) s with hadef
  set b : A.obj.obj (op U) := (kernel.ι u).val.app (op U) t with hbdef
  show a * b = 0
  have haφ : φ.hom.app (op U) a = 0 := by
    rw [← hψapp U a]
    exact hker U s
  have hbφ : φ.hom.app (op U) b = 0 := by
    rw [← hψapp U b]
    exact hker U t
  obtain ⟨S, hS, hfact⟩ := hcover U
  apply Stacks.Sites.RingSections.section_eq_of_locally_eq τ A.property hS
  intro W f hf
  obtain ⟨V, hV, g, h, rfl⟩ := hfact f hf
  have haV : φ.hom.app (op V) ((A.obj.map g.op) a) = 0 := by
    rw [hnat g a, haφ]
    exact map_zero _
  have hbV : φ.hom.app (op V) ((A.obj.map g.op) b) = 0 := by
    rw [hnat g b, hbφ]
    exact map_zero _
  have hprod : ((A.obj.map g.op) a) * ((A.obj.map g.op) b) = 0 :=
    hP V hV _ _ haV hbV
  rw [hres_mul, hres_comp h g a, hres_comp h g b, ← hres_mul, hprod, hres_zero, hres_zero]










end

section

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}}

/-- Naturality of the pulled-back ring sections at the identity under restriction
along a morphism in the target site and along a morphism of indexing objects:
if a point `p` restricts to the transport of a point `p'` along `k`, then the
pulled-back section restricts accordingly. Step of `square_zero_etale_kernel`. -/
theorem cotangentPulledBackRingSections_id_map_restrict
    {V V' : C} {U U' : D} (f : U' ⟶ U) (k : V' ⟶ V)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (p' : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U'))
    (hp : ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op) p =
      ((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map k))).hom.app (op U')) p')
    (x : A.obj.obj (op V)) :
    (((Sheaf.ringedInverseImage g).obj A).obj.map f.op).hom
        (cotangentPulledBackRingSections g (𝟙 _) p x) =
      cotangentPulledBackRingSections g (𝟙 _) p' ((A.obj.map k.op).hom x) := by
  have hspec : ∀ {W : C} {X : D}
      (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op X))
      (z : A.obj.obj (op W)),
      cotangentPulledBackRingSections g (𝟙 _) q z =
        evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A)) g q
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
            (𝟙 ((Sheaf.ringedInverseImage g).obj A))).hom.app (op W)) z) :=
    fun {W} {X} q z => (cotangentPulledBackRingSections_exists g (𝟙 _) q).choose_spec z
  have hevalU : ∀ {W : C}
      (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U))
      (y : ((Sheaf.ringedDirectImage g).obj
        ((Sheaf.ringedInverseImage g).obj A)).obj.obj (op W)),
      evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A)) g
          (((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op) q) y =
        (((Sheaf.ringedInverseImage g).obj A).obj.map f.op).hom
          (evaluateDirectImageSection
            (F := (sheafCompose K (forget CommRingCat.{w})).obj
              ((Sheaf.ringedInverseImage g).obj A)) g q y) := by
    intro W q y
    simp only [evaluateDirectImageSection, NatTrans.naturality_apply]
    rfl
  have hevalV : ∀ {W W' : C} (kk : W' ⟶ W)
      (q' : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W'))).obj.obj (op U'))
      (y : ((Sheaf.ringedDirectImage g).obj
        ((Sheaf.ringedInverseImage g).obj A)).obj.obj (op W)),
      evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A)) g
          (((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map kk))).hom.app
            (op U')) q') y =
        evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A)) g q'
          (((g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A))).obj.map kk.op) y) := by
    intro W W' kk q' y
    have hlv : ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm
            (((g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj
              ((Sheaf.ringedInverseImage g).obj A))).obj.map kk.op) y)) =
        ((presheafToSheaf J (Type w)).map (yoneda.map kk)) ≫
          ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
            (yonedaEquiv.symm y) := by
      rw [← yonedaEquiv_symm_naturality_left kk
        ((g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj
          ((Sheaf.ringedInverseImage g).obj A))).obj) y]
      exact (sheafificationAdjunction J (Type w)).homEquiv_naturality_left_symm
        (yoneda.map kk) (yonedaEquiv.symm y)
    have hmor : g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map kk)) ≫
          (g.adj.homEquiv _ _).symm
            (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
              (yonedaEquiv.symm y)) =
        (g.adj.homEquiv _ _).symm
          (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
            (yonedaEquiv.symm
              (((g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj
                ((Sheaf.ringedInverseImage g).obj A))).obj.map kk.op) y))) := by
      rw [hlv]
      exact (g.adj.homEquiv_naturality_left_symm _ _).symm
    have happ := congrArg (fun m => m.hom.app (op U') q') hmor
    show (((g.adj.homEquiv _ _).symm
        (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm y))).hom.app (op U'))
        (((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map kk))).hom.app
          (op U')) q') =
      (((g.adj.homEquiv _ _).symm
        (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm
            (((g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj
              ((Sheaf.ringedInverseImage g).obj A))).obj.map kk.op) y)))).hom.app
        (op U')) q'
    exact happ
  have ht : ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
        (𝟙 ((Sheaf.ringedInverseImage g).obj A))).hom.app (op V'))
      ((A.obj.map k.op).hom x)) =
      (((g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj
        ((Sheaf.ringedInverseImage g).obj A))).obj.map k.op)
        ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
          (𝟙 ((Sheaf.ringedInverseImage g).obj A))).hom.app (op V)) x)) :=
    NatTrans.naturality_apply _ k.op x
  calc (((Sheaf.ringedInverseImage g).obj A).obj.map f.op).hom
        (cotangentPulledBackRingSections g (𝟙 _) p x)
      = evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A)) g
          (((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op) p)
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
            (𝟙 ((Sheaf.ringedInverseImage g).obj A))).hom.app (op V)) x) := by
        rw [hspec p x]
        exact (hevalU p _).symm
    _ = evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A)) g
          (((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map k))).hom.app
            (op U')) p')
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
            (𝟙 ((Sheaf.ringedInverseImage g).obj A))).hom.app (op V)) x) := by
        rw [hp]
    _ = evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A)) g p'
          (((g.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A))).obj.map k.op)
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
              (𝟙 ((Sheaf.ringedInverseImage g).obj A))).hom.app (op V)) x)) :=
        hevalV k p' _
    _ = evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage g).obj A)) g p'
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
            (𝟙 ((Sheaf.ringedInverseImage g).obj A))).hom.app (op V'))
            ((A.obj.map k.op).hom x)) := by
        rw [← ht]
    _ = cotangentPulledBackRingSections g (𝟙 _) p' ((A.obj.map k.op).hom x) :=
        (hspec p' _).symm

/-- Test products in an inverse-image kernel on charts whose point factors every
point into a member of a covering class. The two sections can require different
representatives and different covers. -/
private theorem squareZero_of_chart_points
    [HasColimitsOfSize.{w, w} (Sheaf K (Type w))]
    {B : Sheaf K CommRingCat.{w}} (φ : (Sheaf.ringedInverseImage g).obj A ⟶ B)
    (F : C ⥤ Sheaf K (Type w))
    (e : ∀ V, g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ≅ F.obj V)
    (hnat : ∀ {V V' : C} (k : V' ⟶ V), (e V').inv ≫
      g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map k)) ≫ (e V).hom = F.map k)
    (hepi : ∀ (V : C) (S : Sieve V), S ∈ J V →
      Epi (Sigma.desc fun i : Σ W : C, {k : W ⟶ V // S.arrows k} => F.map i.2.1))
    (P : C → Prop) (Q : D → Prop)
    (hC : ∀ V : C, ∃ S ∈ J V, ∀ ⦃W⦄ (a : W ⟶ V), S.arrows a →
      ∃ (V' : C) (_ : P V') (k : V' ⟶ V) (l : W ⟶ V'), a = l ≫ k)
    (hD : ∀ U : D, ∃ S ∈ K U, ∀ ⦃W⦄ (a : W ⟶ U), S.arrows a →
      ∃ (U' : D) (_ : Q U') (k : U' ⟶ U) (l : W ⟶ U'), a = l ≫ k)
    (hchart : ∀ U : D, Q U → ∃ (V : C) (p : (F.obj V).obj.obj (op U)),
      (∀ (W : C), P W → ∀ q : (F.obj W).obj.obj (op U),
        ∃ k : V ⟶ W, (F.map k).hom.app (op U) p = q) ∧
      ∀ x y : A.obj.obj (op V),
        cotangentPulledBackRingSections g φ ((e V).inv.hom.app (op U) p) x = 0 →
        cotangentPulledBackRingSections g φ ((e V).inv.hom.app (op U) p) y = 0 →
        x * y = 0)
    (U : D) (x y : ((Sheaf.ringedInverseImage g).obj A).obj.obj (op U))
    (hx : φ.hom.app (op U) x = 0) (hy : φ.hom.app (op U) y = 0) : x * y = 0 := by
  let R := ((Sheaf.ringedInverseImage g).obj A).obj
  have refinePoint {V : C} {W : D} (q : (F.obj V).obj.obj (op W)) :
      ∃ S ∈ K W, ∀ ⦃W'⦄ (f : W' ⟶ W), S.arrows f →
        ∃ (V' : C) (_ : P V') (k : V' ⟶ V) (r : (F.obj V').obj.obj (op W')),
          (F.map k).hom.app (op W') r = (F.obj V).obj.map f.op q := by
    obtain ⟨S, hS, hs⟩ := hC V
    obtain ⟨T, hT, ht⟩ := Stacks.CategoryTheory.Sheaf.exists_sieve_of_isLocallySurjective_sigmaDesc
      (fun i : Σ Z : C, {k : Z ⟶ V // S.arrows k} => F.map i.2.1)
      ((Sheaf.isLocallySurjective_iff_epi _).mpr (hepi V S hS)) q
    refine ⟨T, hT, ?_⟩
    intro W' f hf
    obtain ⟨⟨Z, a, ha⟩, t, h⟩ := ht f hf
    obtain ⟨V', hV', k, l, rfl⟩ := hs a ha
    refine ⟨V', hV', k, (F.map l).hom.app (op W') t, ?_⟩
    exact (congrArg (fun m => m.hom.app (op W') t) (F.map_comp l k)).symm.trans h
  have hcomp {X Y Z : D} (a : X ⟶ Y) (b : Y ⟶ Z) (z : R.obj (op Z)) :
      R.map (a ≫ b).op z = R.map a.op (R.map b.op z) := by simp
  have hker {X : D} (b : X ⟶ U) (z : R.obj (op U)) (hz : φ.hom.app (op U) z = 0) :
      φ.hom.app (op X) (R.map b.op z) = 0 := by
    refine (NatTrans.naturality_apply φ.hom b.op z).trans ?_
    rw [hz]
    exact map_zero _
  obtain ⟨hlocal, heval⟩ := ringedInverseImage_sections_locally_pulledBack g A
  obtain ⟨S, hS, sx⟩ := hlocal U x
  obtain ⟨T, hT, sy⟩ := hlocal U y
  apply Stacks.Sites.RingSections.section_eq_of_locally_eq K
    ((Sheaf.ringedInverseImage g).obj A).property (K.intersection_covering hS hT)
  intro W f hf
  obtain ⟨Vx, px, a, ha⟩ := sx f hf.1
  obtain ⟨Vy, py, b, hb⟩ := sy f hf.2
  obtain ⟨S', hS', sx'⟩ := refinePoint ((e Vx).hom.hom.app (op W) px)
  obtain ⟨T', hT', sy'⟩ := refinePoint ((e Vy).hom.hom.app (op W) py)
  apply Stacks.Sites.RingSections.section_eq_of_locally_eq K
    ((Sheaf.ringedInverseImage g).obj A).property (K.intersection_covering hS' hT')
  intro W' d hd
  obtain ⟨Vx', hx', kx, rx, hrx⟩ := sx' d hd.1
  obtain ⟨Vy', hy', ky, ry, hry⟩ := sy' d hd.2
  obtain ⟨L, hL, hl⟩ := hD W'
  apply Stacks.Sites.RingSections.section_eq_of_locally_eq K
    ((Sheaf.ringedInverseImage g).obj A).property hL
  intro Z m hm
  obtain ⟨U', hU', t, l, rfl⟩ := hl m hm
  obtain ⟨V, p, hp, hzero⟩ := hchart U' hU'
  let p₀ := (e V).inv.hom.app (op U') p
  let r := cotangentPulledBackRingSections g (A := A) (𝟙 _) p₀
  have descend {Y Y' : C} (hY' : P Y') (k : Y' ⟶ Y)
      (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj Y))).obj.obj (op W))
      (s : (F.obj Y').obj.obj (op W'))
      (hs : (F.map k).hom.app (op W') s =
        (F.obj Y).obj.map d.op ((e Y).hom.hom.app (op W) q))
      (z : A.obj.obj (op Y)) (v : R.obj (op U))
      (hz : cotangentPulledBackRingSections g (𝟙 _) q z = R.map f.op v) :
      ∃ z' : A.obj.obj (op V), r z' = R.map (t ≫ d ≫ f).op v := by
    obtain ⟨j, hj⟩ := hp Y' hY' ((F.obj Y').obj.map t.op s)
    have he : (F.map (j ≫ k)).hom.app (op U') p =
        (F.obj Y).obj.map (t ≫ d).op ((e Y).hom.hom.app (op W) q) := by
      refine (congrArg (fun m => m.hom.app (op U') p) (F.map_comp j k)).trans ?_
      change (F.map k).hom.app (op U') ((F.map j).hom.app (op U') p) = _
      rw [hj, NatTrans.naturality_apply, hs]
      simp
    have he' : ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj Y))).obj.map
        (t ≫ d).op) q =
        (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map (j ≫ k)))).hom.app (op U') p₀ := by
      have hinj : Function.Injective ((e Y).hom.hom.app (op U')) := by
        exact Function.LeftInverse.injective (g := (e Y).inv.hom.app (op U'))
          (fun z => congrArg (fun m => m.hom.app (op U') z) (e Y).hom_inv_id)
      apply hinj
      exact (NatTrans.naturality_apply (e Y).hom.hom (t ≫ d).op q).trans (he.symm.trans
        (congrArg (fun m => m.hom.app (op U') p) (hnat (j ≫ k))).symm)
    refine ⟨(A.obj.map (j ≫ k).op).hom z, ?_⟩
    refine (cotangentPulledBackRingSections_id_map_restrict g (A := A)
      (t ≫ d) (j ≫ k) q p₀ he' z).symm.trans ?_
    change R.map (t ≫ d).op (cotangentPulledBackRingSections g (𝟙 _) q z) = _
    rw [hz, hcomp, hcomp t, hcomp d]
  obtain ⟨a', ha'⟩ := descend hx' kx px rx hrx a x ha
  obtain ⟨b', hb'⟩ := descend hy' ky py ry hry b y hb
  have hz := hzero a' b'
    ((heval φ p₀ a').trans ((congrArg (φ.hom.app (op U')) ha').trans (hker _ x hx)))
    ((heval φ p₀ b').trans ((congrArg (φ.hom.app (op U')) hb').trans (hker _ y hy)))
  have hprod : R.map (t ≫ d ≫ f).op (x * y) = 0 := by
    rw [map_mul, ← ha', ← hb', ← map_mul, hz, map_zero]
  change R.map (l ≫ t).op (R.map d.op (R.map f.op (x * y))) =
    R.map (l ≫ t).op (R.map d.op (R.map f.op 0))
  rw [hcomp l, ← hcomp d, ← hcomp t, hprod, map_zero, map_zero, map_zero, map_zero]

end

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

set_option quotPrecheck false in
local notation "Chart" T:max A:max => ((schemeEtaleComparisonFunctor T).obj A).object
local notation "Pairs" i:max => sectionPairFunctor (schemeStackMap i) (SchemeDM _) (SchemeDM _)

/-- The point given by a first-order thickening of étale charts factors every
section pair with scheme target, by formal étaleness of the target chart. -/
private theorem squareZeroEtale_chart_pair {T T' : Scheme.{u}} (i : T ⟶ T')
    (A : T.Etale) (B : T'.Etale) (c : A.left ⟶ B.left)
    (hc : c ≫ B.hom = A.hom ≫ i)
    (hfo : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening c) :
    ∃ p : ((Pairs i).obj (Chart T' B)).obj.obj (op (Chart T A)),
      p.1 = AlgSpace.ofScheme.map c ∧
      ∀ (E : T'.Etale) (q : ((Pairs i).obj (Chart T' E)).obj.obj (op (Chart T A))),
        ∃ k : Chart T' B ⟶ Chart T' E, ((Pairs i).map k).hom.app (op (Chart T A)) p = q := by
  have hcomp : (schemeStackMap c).vcomp (schemeStackMap B.hom) =
      (schemeStackMap A.hom).vcomp (schemeStackMap i) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hc]
  let p : ((Pairs i).obj (Chart T' B)).obj.obj (op (Chart T A)) :=
    ⟨AlgSpace.ofScheme.map c, eqToIso hcomp⟩
  have hp : p.1 = AlgSpace.ofScheme.map c := rfl
  refine ⟨p, hp, ?_⟩
  intro E q
  let a : A.left ⟶ E.left := AlgSpace.ofScheme.preimage q.1
  have ha : AlgSpace.ofScheme.map a = q.1 := AlgSpace.ofScheme.map_preimage _
  have hsq : a ≫ E.hom = A.hom ≫ i := by
    have hh := hom_eq (yoneda.obj T') (T := A.left)
      ((q.2.hom.as.app ⟨op A.left⟩).toNatTrans.app
        (show ULift.{u + 1} (Discrete (A.left ⟶ A.left)) from ⟨⟨𝟙 A.left⟩⟩))
    change (q.1.hom.app (op A.left) (𝟙 A.left)) ≫ E.hom = (𝟙 A.left ≫ A.hom) ≫ i at hh
    rw [← ha, AlgSpace.ofScheme_map_hom] at hh
    change (𝟙 A.left ≫ a) ≫ E.hom = (𝟙 A.left ≫ A.hom) ≫ i at hh
    simpa only [Category.id_comp] using hh
  have : Stacks.AlgebraicGeometry.Unramified E.hom :=
    Stacks.AlgebraicGeometry.unramified_of_etale E.hom
  obtain ⟨l, ⟨hl, hl'⟩, -⟩ := Stacks.AlgebraicGeometry.FormallyEtale.existsUnique_lift E.hom
    (Stacks.AlgebraicGeometry.formallyEtale_of_unramified_flat E.hom) c hfo B.hom a
    (hsq.trans hc.symm)
  let k : B ⟶ E := MorphismProperty.Over.homMk l hl'
  let j : Chart T' B ⟶ Chart T' E := (inducedFunctor
    (fun Q : SchemeChartEtaleObjectData (schemeStack T').toSchPseudofunctor => Q.object)).map
      ((schemeEtaleComparisonFunctor T').map k)
  have hj : j.φ = AlgSpace.ofScheme.map l := schemeEtaleComparisonFunctor_map_φ T' k
  have hext : ∀ s t : ((Pairs i).obj (Chart T' E)).obj.obj (op (Chart T A)),
      s.1 = t.1 → s = t := by
    rintro ⟨φ, ε⟩ ⟨ψ, δ⟩ (h : φ = ψ)
    subst ψ
    have hsub : ∀ (C : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (M N : (schemeStack T').toSchPseudofunctor.obj C), Subsingleton (M ⟶ N) :=
      fun _ M N => inferInstanceAs
        (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
    have hεδ : ε = δ := by
      apply Iso.ext
      ext C x
      exact (hsub C _ _).elim _ _
    rw [hεδ]
  refine ⟨j, hext _ _ ?_⟩
  refine (sectionPairFunctor_map_fst (schemeStackMap i) (SchemeDM T') (SchemeDM T)
    j (Chart T A) p).trans ?_
  exact (congrArg₂ (fun f g => f ≫ g) hp hj).trans
    ((AlgSpace.ofScheme.map_comp c l).symm.trans ((congrArg AlgSpace.ofScheme.map hl).trans ha))

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "Jsch" T:max => etaleTopology (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "UnitSch" T:max =>
  toSheafify (Jsch T) (structurePresheaf (schemeStack T).toSchPseudofunctor)

/-- A homomorphism on chart sections which takes regular functions to their
pullbacks along a first-order thickening has square-zero kernel. -/
private theorem squareZeroEtale_chart_sections {T T' : Scheme.{u}}
    (A : T.Etale) (B : T'.Etale) (c : A.left ⟶ B.left)
    (hfo : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening c)
    (r : (Struct T').obj.obj (op (Chart T' B)) →+* (Struct T).obj.obj (op (Chart T A)))
    (hr : ∀ s : globalFunctions (yoneda.obj B.left),
      r ((UnitSch T').app (op (Chart T' B)) s) =
        (UnitSch T).app (op (Chart T A)) (globalFunctionsMap (yoneda.map c) s)) :
    ∀ x y, r x = 0 → r y = 0 → x * y = 0 := by
  have : IsClosedImmersion c := hfo.1
  have hsh (X : Scheme.{u}) : Presheaf.IsSheaf (Jsch X)
      (structurePresheaf (schemeStack X).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
      (structurePresheaf_isSheaf (schemeStack X))
  let uB : globalFunctions (yoneda.obj B.left) →+* (Struct T').obj.obj (op (Chart T' B)) :=
    ((UnitSch T').app (op (Chart T' B))).hom
  let uA : globalFunctions (yoneda.obj A.left) →+* (Struct T).obj.obj (op (Chart T A)) :=
    ((UnitSch T).app (op (Chart T A))).hom
  let eB := representedGlobalSectionsEvaluation B.left
  let eA := representedGlobalSectionsEvaluation A.left
  have lift (x : (Struct T').obj.obj (op (Chart T' B))) (hx : r x = 0) :
      ∃ z : Γ(B.left, ⊤), z ∈ c.ker.sections ⊤ ∧ uB (eB.symm z) = x := by
    let s : globalFunctions (yoneda.obj B.left) :=
      (isoSheafify _ (hsh T')).inv.app (op (Chart T' B)) x
    have hs : uB s = x := (isoSheafify _ (hsh T')).inv_hom_id_app_apply _ x
    have hz : uB (eB.symm (eB s)) = x := by rw [eB.symm_apply_apply, hs]
    refine ⟨eB s, (Scheme.Hom.mem_ker_sections_iff c).mpr ?_, hz⟩
    have hinj : Function.Injective uA :=
      Function.LeftInverse.injective
        (g := ((isoSheafify _ (hsh T)).inv.app (op (Chart T A))).hom)
        (fun z => (isoSheafify _ (hsh T)).hom_inv_id_app_apply _ z)
    apply eA.symm.injective
    apply hinj
    have hzero : uA (eA.symm 0) = 0 :=
      (congrArg uA (map_zero eA.symm)).trans (map_zero uA)
    have hres := representedGlobalSectionsEvaluation_transport B.left A.left c (eB s)
    exact (congrArg uA hres).symm.trans
      ((hr (eB.symm (eB s))).symm.trans ((congrArg r hz).trans (hx.trans hzero.symm)))
  intro x y hx hy
  obtain ⟨s, hs, rfl⟩ := lift x hx
  obtain ⟨t, ht, rfl⟩ := lift y hy
  have hm := Scheme.IdealSheafData.mul_mem_sections_mul hs ht
  rw [← pow_two, hfo.2] at hm
  have hst : s * t = 0 := by simpa using hm
  have hmul : eB.symm s * eB.symm t = 0 :=
    (map_mul eB.symm s t).symm.trans ((congrArg eB.symm hst).trans (map_zero eB.symm))
  exact (map_mul uB _ _).symm.trans ((congrArg uB hmul).trans (map_zero uB))

/-- For a square-zero immersion of schemes, the inverse-image structure map of the
induced étale ringed-topos morphism between their associated Deligne–Mumford stacks
has square-zero kernel. -/
@[blueprint "square_zero_etale_kernel"]
theorem squareZeroEtaleKernel {T T' : Scheme.{u}} (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i) :
    cotangentStructureKernelSquareZero.{u + 1}
      (let φ : (Sheaf.ringedInverseImage
          (schemeMapToEtaleRingedTopos i).geometric).obj
            (structureSheafCommRing (schemeStack T').toSchPseudofunctor) ⟶
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor) :=
          EtaleStructureMap i
        φ) := by
  classical
  obtain ⟨hci, hsq⟩ := hi
  let P : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor → Prop := fun V =>
    ∃ (A : T.Etale) (_ : IsAffine A.left) (B : T'.Etale) (_ : IsAffine B.left)
      (c : A.left ⟶ B.left), IsPullback c A.hom B.hom i ∧
      V = ((schemeEtaleComparisonFunctor T).obj A).object
  have hD : ∀ U, ∃ S ∈ (Jsch T) U, ∀ ⦃W⦄ (f : W ⟶ U), S.arrows f →
      ∃ (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
        (_ : P V) (g : V ⟶ U) (k : W ⟶ V), f = k ≫ g := by
    intro U
    obtain ⟨S, hS, hf⟩ := squareZeroEtaleQuotient_coverAff_shared i hci hsq U
    refine ⟨S, hS, ?_⟩
    intro W f h
    obtain ⟨A, hA, B, hB, c, hc, g, k, hk⟩ := hf f h
    exact ⟨_, ⟨A, hA, B, hB, c, hc, rfl⟩, g, k, hk⟩
  let C : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor → Prop :=
    fun V => ∃ E : T'.Etale, V = Chart T' E
  have hC : ∀ U, ∃ S ∈ (Jsch T') U, ∀ ⦃W⦄ (f : W ⟶ U), S.arrows f →
      ∃ (V : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor)
        (_ : C V) (g : V ⟶ U) (k : W ⟶ V), f = k ≫ g := by
    intro U
    have hid : (𝟙 T' : T' ⟶ T').ker ^ 2 = 0 := by
      rw [Scheme.Hom.ker_eq_bot_of_isIso]
      exact zero_pow (by decide : 2 ≠ 0)
    obtain ⟨S, hS, hf⟩ := squareZeroEtaleQuotient_coverAff_shared (𝟙 T') inferInstance hid U
    refine ⟨S, hS, ?_⟩
    intro W f h
    obtain ⟨A, _, _, _, _, _, g, k, hk⟩ := hf f h
    exact ⟨_, ⟨A, rfl⟩, g, k, hk⟩
  let gs := schemeStackMap i
  let geom := inducedEtaleGeometricMorphism gs (SchemeDM T') (SchemeDM T)
  let φ : (Sheaf.ringedInverseImage geom).obj (Struct T') ⟶ Struct T := EtaleStructureMap i
  let : HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts (schemeStack T') (SchemeDM T')
  let : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor) :=
    etaleSite_hasPullbacks (schemeStack T').toSchPseudofunctor
  let : PreservesLimitsOfShape (Discrete WalkingPair) (Pairs i) :=
    sectionPairFunctor_preservesBinaryProducts gs (SchemeDM T') (SchemeDM T)
  let : PreservesLimitsOfShape WalkingCospan (Pairs i) :=
    sectionPairFunctor_preservesPullbacks gs (SchemeDM T') (SchemeDM T)
  let : HasWeakSheafify (Jsch T) (Type (u + 1)) :=
    (instHasSheafifyType (J := Jsch T)).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf (Jsch T) (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let : Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor =>
      terminal.from ((Pairs i).obj V)) :=
    sectionPair_globalCoproductEpi gs (SchemeDM T') (SchemeDM T)
  have hsieve := sectionPairCoveringForFu gs (SchemeDM T') (SchemeDM T)
  let e := inverse_image_sheafified_representable (Jsch T') (Jsch T) (Pairs i) hsieve
  have he := f_u_representable_eval (Jsch T') (Jsch T) (Pairs i) hsieve
  refine cotangentStructureKernelSquareZero_of_coverFactor φ hD (fun U _ =>
    squareZero_of_chart_points geom φ (Pairs i) e he.1 hsieve C P hC hD ?_ U)
  intro V hV
  obtain ⟨A, _, B, _, c, hc, rfl⟩ := hV
  have hfo : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening c :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hc.flip hci,
      Stacks.Thickenings.ker_pow_eq_bot_of_isPullback hc hci hsq⟩
  obtain ⟨p, hp, hfac⟩ := squareZeroEtale_chart_pair i A B c hc.w hfo
  refine ⟨Chart T' B, p, ?_, ?_⟩
  · rintro _ ⟨E, rfl⟩ q
    exact hfac E q
  · apply squareZeroEtale_chart_sections A B c hfo
    intro s
    let W := Chart T' B
    let U := Chart T A
    let t := (UnitSch T').app (op W) s
    let β := structureSheafRingMap gs (SchemeDM T') (SchemeDM T)
    have hβ : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ φ =
        β := Equiv.apply_symm_apply _ _
    let q := (e W).inv.hom.app (op U) p
    have heval := (cotangentPulledBackRingSections_exists geom φ q).choose_spec t
    refine heval.trans ?_
    have hβt : β.hom.app (op W) t = sectionwiseValue gs (SchemeDM T') (SchemeDM T) W s :=
      structureSheafRingMap_toSheafify_app gs (SchemeDM T') (SchemeDM T) W s
    rw [hβ, hβt]
    have h := he.2 ((sheafCompose (Jsch T) (forget CommRingCat.{u + 1})).obj (Struct T)) W
      (sectionwiseValue gs (SchemeDM T') (SchemeDM T) W s)
    refine (congrArg (fun m => m.hom.app (op U) p) h).trans ?_
    refine (sectionwiseValue_hom_app_apply gs (SchemeDM T') (SchemeDM T) W s (op U) p).trans ?_
    rw [hp, AlgSpace.ofScheme_map_hom]
    rfl

end HodgeAtoms.Stack
