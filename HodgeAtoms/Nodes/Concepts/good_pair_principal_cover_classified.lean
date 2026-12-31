module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.overStackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.edidinGrahamMixedQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor_flat
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped AlgebraicGeometry Bicategory MonoidalCategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (G B : Over S) [GrpObj G] [IsAffineHom G.hom]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom]
variable {Q : StackOver S}
variable (actionQuotient : StackOver.Hom Q (quotientStackOver G (Over.mk (𝟙 S))))
variable (P : QuotientStackObj G (Over.mk (𝟙 S)) B)
variable (classifying : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
  (quotientStackOver G (Over.mk (𝟙 S))))
variable (_classifies : Nonempty
  ((classifying.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
    (show (quotientStackOver G (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
      SliceExtension.mk B.hom P)))

/-- The principal cover of the general mixed quotient, for a group scheme
`G` that is flat and locally of finite presentation over `S`, sits in a
two-Cartesian square over the classifying map to the classifying stack and the
neutral section: the cover is the two-fibre product `Z ×_B U`, and its
projection to `Z` and the map to the neutral point form a Cartesian square
over the classifying maps. -/
@[blueprint "good_pair_principal_cover_classified"]
theorem goodPairPrincipalCoverClassified :
    let point := Over.mk (𝟙 S)
    let BT := quotientStackOver G point
    let Z := edidinGrahamMixedQuotient (G := G) (B := B) (Q := Q)
      actionQuotient P classifying _classifies
    let b : StackOver.Hom (schemeOverStack P.E) (schemeOverStack B) :=
      StackOver.Hom.mk' (overStackMap P.π) (fun T x => by
        change (pt (yoneda.obj P.E.left) x ≫ P.π.left) ≫ B.hom =
          pt (yoneda.obj P.E.left) x ≫ P.E.hom
        rw [Category.assoc, P.π.w])
    let cover := StackOver.twoFibreProduct
      (StackOver.twoFibreProductSnd actionQuotient classifying) b
    let projection : StackOver.Hom cover Z :=
      StackOver.twoFibreProductFst (StackOver.twoFibreProductSnd actionQuotient classifying) b
    let classifier : StackOver.Hom Z BT :=
      @CategoryStruct.comp (Over (schemeStack S)) _ _ _ _ (StackOver.twoFibreProductFst actionQuotient classifying) actionQuotient
    ∃ (neutral : QuotientStackObj G point point) (sectionMap : point ⟶ neutral.E)
      (_ : sectionMap ≫ neutral.π = 𝟙 point) (e : StackOver.Hom (schemeOverStack point) BT)
      (_ : Nonempty ((e.left.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅
        (show BT.X.toSchPseudofunctor.obj ⟨op S⟩ from SliceExtension.mk (𝟙 S) neutral)))
      (w : StackOver.Hom cover (schemeOverStack point)),
      IsTwoCartesian projection.left w.left classifier.left e.left := by
  intro point BT Z b cover projection classifier
  let neutral : QuotientStackObj G point point :=
    { E := G ⊗ point
      π := snd G point
      act := TauCeti.freeModObj G point
      isTorsor := trivialTorsor_isFppfGTorsor_of_flat G point
      eps := snd G point
      isEquivariant := by
        let _ : ModObj G (G ⊗ point) := TauCeti.freeModObj G point
        exact ⟨Over.mkIdTerminal.hom_ext _ _⟩ }
  let sectionMap : point ⟶ neutral.E :=
    CartesianMonoidalCategory.lift (toUnit point ≫ η[G]) (𝟙 point)
  have hsec : sectionMap ≫ neutral.π = 𝟙 point :=
    CartesianMonoidalCategory.lift_snd _ _
  obtain ⟨e, he⟩ := torsor_classifyingMap_exists G point neutral
  let q : Over.mk (AlgSpace.ofScheme.map P.E.hom) ⟶
      Over.mk (AlgSpace.ofScheme.map point.hom) :=
    Over.homMk (AlgSpace.ofScheme.map P.E.hom) (by
      dsimp only [Over.mk_hom]
      rw [show point.hom = 𝟙 S from rfl]
      exact Category.comp_id _)
  let w : StackOver.Hom cover (schemeOverStack point) :=
    @CategoryStruct.comp (Over (schemeStack S)) _ _ _ _
      (StackOver.twoFibreProductSnd (StackOver.twoFibreProductSnd actionQuotient classifying) b)
      (StackOver.ofAlgSpaceMap q)
  refine ⟨neutral, sectionMap, hsec, e, he, w, ?_⟩
  let sndZ := StackOver.twoFibreProductSnd actionQuotient classifying
  let sndE := StackOver.twoFibreProductSnd sndZ b
  have SQ1 : IsTwoCartesian projection.left sndE.left sndZ.left b.left :=
    (stackTwoFibreProductCartesianCell sndZ.left b.left).1
  have hτ : IsTwoCartesian (StackOver.ofAlgSpaceMap q).left b.left e.left classifying.left := by
    have h₁ : (StackOver.ofAlgSpaceMap q).left = schemeStackMap P.E.hom := by
      rw [StackOver.ofAlgSpaceMap_left, schemeStackMap_def]
      rfl
    rw [h₁]
    exact torsor_total_isTwoCartesian G P classifying.left _classifies neutral sectionMap hsec
      e.left he
  have hS1 : IsTwoCartesian sndE.left projection.left b.left sndZ.left :=
    isTwoCartesian_swap SQ1
  have h1 : IsTwoCartesian w.left projection.left e.left (sndZ.left.vcomp classifying.left) :=
    isTwoCartesian_paste_left hτ hS1 rfl rfl
  have h2 : IsTwoCartesian projection.left w.left (sndZ.left.vcomp classifying.left) e.left :=
    isTwoCartesian_swap h1
  have h2' : IsTwoCartesian w.left projection.left e.left (sndZ.left.vcomp classifying.left) :=
    isTwoCartesian_swap h2
  have eC : @Iso _ Pseudofunctor.StrongTrans.homCategory (sndZ.left.vcomp classifying.left)
      classifier.left :=
    (twoFibreProductComm actionQuotient.left classifying.left).symm
  have h3 : IsTwoCartesian w.left projection.left e.left classifier.left :=
    isTwoCartesian_of_iso_bottom eC h2'
  exact isTwoCartesian_swap h3

end HodgeAtoms.Stack
