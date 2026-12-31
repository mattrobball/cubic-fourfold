module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
  {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver (Spec (.of ℂ))}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- The map `ν` from `Q` to the universal curve over the stack of stable maps is the node of the glued
curves: over every family of `Q` it is the point of the glued curve at which the mark `i₁` of the first
piece is glued to the mark `i₂` of the second. -/
def OneNodeCutGluing.IsNode (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM)
    (ν : StackInGroupoids.Hom Q.X U.U) : Prop :=
  letI := degreeStableMapProperty_isClosed Y k β
  Nonempty (Cell(Q.X, M(Y,k,β).X; ν.vcomp U.π, g.left)) ∧
  ∀ (T : Over (Spec (.of ℂ))) (z : Q.X.toSchPseudofunctor.obj ⟨op T.left⟩)
    (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op T⟩)
    (_ : (g.left.app ⟨op T.left⟩).toFunctor.obj z =
      SliceExtension.mk (F := (degreeStableMapProperty Y k β).fullsubcategory) T.hom ξ)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left)
    (_ : HEq s ((fam(x,Y,n₁,β₁).obj ⟨T.left, z⟩).fiber.of.obj.curve.marking i₁ ≫
      (G.glue ⟨T.left, z⟩).left)),
    Nonempty ((ULiftHom.objUp.{1, 1} ((ν.app ⟨op T.left⟩).toFunctor.obj z) :
        (U.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T.left⟩) ≅
      (U.eU.app ⟨op T.left⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y k β).1) T.hom
        (tautologicalCurvePoint Y k β T (ULiftHom.objUp.{1, 1} ξ) s hs)))

/-- **The virtual class of the stable maps with a chosen node.** The universal curve is embedded in a
smoothing family with smooth nodal locus. The virtual class of the stable maps, pulled back to the
universal curve, has a refined Gysin pullback to its nodal locus. The class `c` on `Q` is the pullback
of this class along the étale map from `Q` to the nodal locus given by the node of the glued curves. -/
def OneNodeCutGluing.IsNodeClass (G : OneNodeCutGluing Y i₁ i₂ e x y g) {m : ℤ}
    (c : rationalChowGroup Q.X m) : Prop :=
  ∃ (hM : IsSeparatedDMFiniteType M(Y,k,β)) (hQ : IsSeparatedDMFiniteType Q)
    (U : StableMapMarkedCotangentPresentation Y k β hM.1) (ν : StackInGroupoids.Hom Q.X U.U)
    (_ : G.IsNode U ν),
    let C : StackOver (Spec (.of ℂ)) := ⟨U.U, U.π.vcomp M(Y,k,β).toBase⟩
    ∃ (hC : IsSeparatedDMFiniteType C) (π : StackOver.Hom C M(Y,k,β)) (_ : π.left = U.π)
      (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
      (A : GWSmoothingAmbient π),
      let Z := StackOver.twoFibreProduct A.toTotal A.inc
      let hZ : IsSeparatedDMFiniteType Z := twoFibreProduct_dmFiniteType A.nodesDM A.totalDM hC A.inc A.toTotal
      ∃ (u : StackOver.Hom Q Z)
        (_ : Nonempty (Cell(Q.X, U.U; u.left.vcomp (StackOver.twoFibreProductFst A.toTotal A.inc).left, ν)))
        (flat' : IsFlatMorphismDMStacks u.left) (zero : IsPureRelativeDimensionDMStacks u.left 0)
        (d : ℤ) (hd : d + (1 : ℕ) - (2 : ℕ) + (0 : ℕ) = m),
        c = rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat' 0 zero _
          (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _
            (rationalChowFlatPullback hC hM π flat 1 one d (virtualFundamentalClass Y k β d))))

end HodgeAtoms
