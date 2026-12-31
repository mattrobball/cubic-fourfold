module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates_public.IsLocalObjectProperty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The full sub-pseudofunctor of `W'` cut out by `invariantAffineOpenQ` is an fppf stack,
when `o` is an open immersion: the defining factorisation property is fppf-local on the base
scheme, because factorisation through an open immersion descends along a cover. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_data_q_stack"]
theorem invariantAffineOpenQ_fullsubcategory_isStack (W' : StackInGroupoids.{u}) (P : Scheme.{u})
    (pW' : StackInGroupoids.Hom (schemeStack P) W') (V0 : Scheme.{u}) (o : V0 ⟶ P)
    (ho : AlgebraicGeometry.IsOpenImmersion o)
    [(invariantAffineOpenQ W' P pW' V0 o).IsClosedUnderMapObj] :
    (invariantAffineOpenQ W' P pW' V0 o).fullsubcategory.IsStack Scheme.fppfTopology := by
  haveI := ho
  haveI hStack : W'.toSchPseudofunctor.IsStack Scheme.fppfTopology := W'.isStack
  have hGrp : ∀ S : Scheme.{u}ᵒᵖ, IsGroupoid (W'.toSchPseudofunctor.obj ⟨S⟩) :=
    fun S => W'.isGroupoid S.unop
  haveI hIso : (invariantAffineOpenQ W' P pW' V0 o).IsClosedUnderIsomorphisms :=
    ⟨fun X => ⟨fun {b c} e hb => by
      rw [invariantAffineOpenQ_prop] at hb ⊢
      intro S g u hug
      obtain ⟨e2⟩ := hug
      exact hb S g u ⟨((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e) ≪≫ e2⟩⟩⟩
  rw [SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology hGrp
    (invariantAffineOpenQ W' P pW' V0 o)]
  intro T x R hR hx
  rw [invariantAffineOpenQ_prop]
  intro S g u hug
  obtain ⟨e⟩ := hug
  -- Local factorisations along every arrow of the pulled-back cover.
  have hw : ∀ {S' : Scheme.{u}} (f : S' ⟶ S), (Sieve.pullback g R).arrows f →
      ∃ w : S' ⟶ V0, w ≫ o = f ≫ u := by
    intro S' f hf
    have hfR : R (f ≫ g) := by
      rw [Sieve.pullback_arrows] at hf
      exact hf
    have hQ := hx (f ≫ g) hfR
    rw [invariantAffineOpenQ_prop] at hQ
    refine hQ S' (𝟙 S') (f ≫ u) ⟨?_⟩
    -- the iso chain `𝟙^* (f≫g)^* x ≅ point (f≫u)`
    let e1 : ((W'.toSchPseudofunctor.map (𝟙 S').op.toLoc).toFunctor.obj
        ((W'.toSchPseudofunctor.map (f ≫ g).op.toLoc).toFunctor.obj x)) ≅
        ((W'.toSchPseudofunctor.map (f ≫ g).op.toLoc).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (W'.toSchPseudofunctor.mapId' _)).app _
    have hcomp : g.op.toLoc ≫ f.op.toLoc = (f ≫ g).op.toLoc := rfl
    let e2 := (Cat.Hom.toNatIso (W'.toSchPseudofunctor.mapComp' g.op.toLoc
      f.op.toLoc (f ≫ g).op.toLoc hcomp)).app x
    let e3 := (W'.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e
    let τ := (ofPresheafHom (yoneda.map u)).vcomp pW'
    let e4 := ((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).app
      (ULift.up (Discrete.mk (𝟙 S)))).symm
    exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4
  -- Glue the local factorisations along the pulled-back covering sieve.
  let wof : ∀ {S' : Scheme.{u}} (f : S' ⟶ S), (Sieve.pullback g R).arrows f → (S' ⟶ V0) :=
    fun {S'} f hf => Classical.choose (hw f hf)
  have hwof : ∀ {S' : Scheme.{u}} (f : S' ⟶ S) (hf : (Sieve.pullback g R).arrows f),
      wof f hf ≫ o = f ≫ u :=
    fun {S'} f hf => Classical.choose_spec (hw f hf)
  have hRS : Sieve.pullback g R ∈ Scheme.fppfTopology S :=
    Scheme.fppfTopology.pullback_stable' g hR
  have hSheaf : ∀ V : Scheme.{u},
      Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj V) :=
    fun V => GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hV : Presieve.IsSheafFor (yoneda.obj V0) (Sieve.pullback g R).arrows :=
    hSheaf V0 _ hRS
  have hP : Presieve.IsSheafFor (yoneda.obj P) (Sieve.pullback g R).arrows :=
    hSheaf P _ hRS
  let famV : Presieve.FamilyOfElements (yoneda.obj V0) (Sieve.pullback g R).arrows :=
    fun {Y} (f : Y ⟶ S) (hf : (Sieve.pullback g R).arrows f) => wof f hf
  have hcompV : famV.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ heq
    show g₁ ≫ wof f₁ h₁ = g₂ ≫ wof f₂ h₂
    apply (cancel_mono o).mp
    rw [Category.assoc, Category.assoc, hwof f₁ h₁, hwof f₂ h₂, ← Category.assoc,
      ← Category.assoc, heq]
  let w : S ⟶ V0 := hV.amalgamate famV hcompV
  refine ⟨w, ?_⟩
  apply hP.isSeparatedFor.ext
  intro Y f hf
  show f ≫ (w ≫ o) = f ≫ u
  rw [← Category.assoc]
  have hwg : f ≫ w = wof f hf := hV.valid_glue hcompV f hf
  rw [hwg, hwof f hf]

end HodgeAtoms.Stack
