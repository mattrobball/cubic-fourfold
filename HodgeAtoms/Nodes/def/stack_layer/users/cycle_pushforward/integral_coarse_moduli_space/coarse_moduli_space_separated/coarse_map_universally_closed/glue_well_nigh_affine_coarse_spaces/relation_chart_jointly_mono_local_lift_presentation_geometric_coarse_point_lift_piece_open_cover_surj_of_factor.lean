module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- If an initial morphism `c` to a scheme `M` factors through an open subscheme
`W` of `M`, then `W` is all of `M` on points: initiality applied to the factorisation,
followed by the open inclusion, exhibits a retraction of `W.ι`, so `W.ι` is surjective
on points. Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_surj_of_factor"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_surj_of_factor
    {F : SchPseudofunctor.{u}} {M : Scheme.{u}}
    (c : Pseudofunctor.StrongTrans F (schemeStack M).toSchPseudofunctor)
    (hc_init : ∀ (A : AlgSpace.{u})
      (ψ : Pseudofunctor.StrongTrans F (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ))
    (W : M.Opens)
    (cW : Pseudofunctor.StrongTrans F (schemeStack W).toSchPseudofunctor)
    (hfac : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((cW).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι))) c)) :
    ∀ x : M.carrier, ∃ y : (W : Scheme.{u}).carrier, W.ι.base y = x := by
  intro x
  obtain ⟨φ, hφ, -⟩ := hc_init (AlgSpace.ofScheme.obj W) cW
  obtain ⟨mφ⟩ := hφ
  obtain ⟨mfac⟩ := hfac
  obtain ⟨f, hf⟩ : ∃ f : M ⟶ (W : Scheme.{u}), yoneda.map f = φ.hom :=
    ⟨yoneda.preimage φ.hom, yoneda.map_preimage φ.hom⟩
  set θ : AlgSpace.ofScheme.obj M ⟶ AlgSpace.ofScheme.obj M :=
    φ ≫ AlgSpace.ofScheme.map W.ι with hθdef
  have hθhom : θ.hom = φ.hom ≫ yoneda.map W.ι := by
    rw [hθdef]
    exact rfl
  have hθmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom θ.hom)) c) := by
    rw [hθhom]
    exact ⟨((Pseudofunctor.StrongTrans.whiskerLeft c
        (Pseudofunctor.ofPresheafMapComp φ.hom (yoneda.map W.ι)).hom) ≫
      (Pseudofunctor.StrongTrans.associator c _ _).inv ≫
      (Pseudofunctor.StrongTrans.whiskerRight ⟨mφ⟩ _) ≫ ⟨mfac⟩).as⟩
  have hidmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom
        (𝟙 (AlgSpace.ofScheme.obj M) :
          AlgSpace.ofScheme.obj M ⟶ AlgSpace.ofScheme.obj M).hom)) c) := by
    exact ⟨((Pseudofunctor.StrongTrans.whiskerLeft c
        (Pseudofunctor.ofPresheafMapId _).hom) ≫
      (Pseudofunctor.StrongTrans.rightUnitor c).hom).as⟩
  obtain ⟨ψ0, -, huniq⟩ := hc_init (AlgSpace.ofScheme.obj M) c
  have hθid : θ = 𝟙 (AlgSpace.ofScheme.obj M) :=
    (huniq θ hθmod).trans (huniq _ hidmod).symm
  have hcomp : f ≫ W.ι = 𝟙 M := by
    have h2 : yoneda.map (f ≫ W.ι) = yoneda.map (𝟙 M) := by
      calc yoneda.map (f ≫ W.ι) = φ.hom ≫ yoneda.map W.ι := by
            rw [yoneda.map_comp, hf]
        _ = θ.hom := hθhom.symm
        _ = (𝟙 (AlgSpace.ofScheme.obj M) :
              AlgSpace.ofScheme.obj M ⟶ AlgSpace.ofScheme.obj M).hom :=
            congrArg (fun g : AlgSpace.ofScheme.obj M ⟶ AlgSpace.ofScheme.obj M => g.hom) hθid
        _ = yoneda.map (𝟙 M) := by exact rfl
    exact CategoryTheory.Functor.Faithful.map_injective h2
  exact ⟨f.base x, by
    have hx := congrArg (fun g : M ⟶ M => g.base x) hcomp
    exact hx⟩

end HodgeAtoms.Stack
