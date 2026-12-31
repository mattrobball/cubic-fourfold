module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class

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

/-- The node of the glued curves lies over the stable map that the glued curves define. -/
theorem OneNodeCutGluing.IsNode.nonempty_iso {G : OneNodeCutGluing Y i₁ i₂ e x y g}
    {hM : IsDeligneMumford M(Y,k,β).X} {U : StableMapMarkedCotangentPresentation Y k β hM}
    {ν : StackInGroupoids.Hom Q.X U.U} (h : G.IsNode U ν) :
    Nonempty (Cell(Q.X, M(Y,k,β).X; ν.vcomp U.π, g.left)) := h.1

/-- Over a family of glued curves, the map to the universal curve is the point where the two pieces are glued. -/
theorem OneNodeCutGluing.IsNode.point {G : OneNodeCutGluing Y i₁ i₂ e x y g}
    {hM : IsDeligneMumford M(Y,k,β).X} {U : StableMapMarkedCotangentPresentation Y k β hM}
    {ν : StackInGroupoids.Hom Q.X U.U} (h : G.IsNode U ν)
    (T : Over (Spec (.of ℂ))) (z : Q.X.toSchPseudofunctor.obj ⟨op T.left⟩) :
    letI := degreeStableMapProperty_isClosed Y k β
    ∀ (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op T⟩)
    (_ : (g.left.app ⟨op T.left⟩).toFunctor.obj z =
      SliceExtension.mk (F := (degreeStableMapProperty Y k β).fullsubcategory) T.hom ξ)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left)
    (_ : HEq s ((fam(x,Y,n₁,β₁).obj ⟨T.left, z⟩).fiber.of.obj.curve.marking i₁ ≫
      (G.glue ⟨T.left, z⟩).left)),
    Nonempty ((ULiftHom.objUp.{1, 1} ((ν.app ⟨op T.left⟩).toFunctor.obj z) :
        (U.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T.left⟩) ≅
      (U.eU.app ⟨op T.left⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y k β).1) T.hom
        (tautologicalCurvePoint Y k β T (ULiftHom.objUp.{1, 1} ξ) s hs))) := h.2 T z

/-- A map to the universal curve that is the point of gluing over every family is the node of the glued curves. -/
theorem OneNodeCutGluing.isNode_of_point (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM)
    (ν : StackInGroupoids.Hom Q.X U.U) (h₁ : Nonempty (Cell(Q.X, M(Y,k,β).X; ν.vcomp U.π, g.left)))
    (h₂ : letI := degreeStableMapProperty_isClosed Y k β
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
          (tautologicalCurvePoint Y k β T (ULiftHom.objUp.{1, 1} ξ) s hs)))) :
    G.IsNode U ν := ⟨h₁, h₂⟩

/-- The data behind the virtual class of the stable maps with a chosen node. -/
theorem OneNodeCutGluing.IsNodeClass.exists_data {G : OneNodeCutGluing Y i₁ i₂ e x y g} {m : ℤ}
    {c : rationalChowGroup Q.X m} (h : G.IsNodeClass c) :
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
            (rationalChowFlatPullback hC hM π flat 1 one d (virtualFundamentalClass Y k β d)))) := h

end HodgeAtoms
