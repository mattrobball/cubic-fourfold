module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.rep_helpers
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

section OfPointwise

attribute [local irreducible] CategoryTheory.Sheaf.modulePullback
  SheafOfModules.pullback SheafOfModules.pushforward CategoryTheory.Sheaf.moduleInverseImage

/-- The pure tensor power of the germ of a representative equals the germ of its explicit pure
tensor power representative. -/
private theorem tensorPowerRationalSection_mk_explicit
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (N : SheafOfModules.{u + 1} (structureSheaf Z.toSchPseudofunctor))
    (k : ℕ) (t : rationalSectionRepresentative Z N) :
    tensorPowerRationalSection N k (rationalSection.mk t) =
      rationalSection.mk ⟨t.1, explicitTensorPowerSections N k t⟩ :=
  (tensorPowerRationalSection_mk N k t).trans
    (rationalSection.sound (tensorPowerRepresentative_germ_explicit N k t))

/-- Abstract germ equality `mk a = rationalSectionMapIso ι (mk b)` from a pointwise section
identity over `b`'s dense open, polymorphic in arbitrary module sheaves `F, G`. -/
@[blueprint "HodgeAtoms.Stack.rationalSection_mk_eq_mapIso_mk_of_pointwise"]
theorem rationalSection_mk_eq_mapIso_mk_of_pointwise
    {X : StackInGroupoids.{u}}
    {F G : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
    (ι : F ≅ G)
    (a : rationalSectionRepresentative X G)
    (b : rationalSectionRepresentative X F)
    (hA : b.1.1 ⊆ a.1.1)
    (hpt : ∀ (W : (denseOpenEtaleSubcategory X b.1)ᵒᵖ),
      a.2.1 (op ⟨W.unop.1, fun T g s => hA (W.unop.2 T g s)⟩) =
        (ι.hom.val.app (op W.unop.1)).hom (b.2.1 (op W.unop))) :
    rationalSection.mk a = rationalSectionMapIso ι (rationalSection.mk b) := by
  rw [rationalSectionMapIso_mk ι b]
  exact rationalSection.sound ⟨b.1, fun x hx => ⟨hA hx, hx⟩, fun W => hpt W⟩

/-- Assembly of the rational-section equality from an arbitrary isomorphism `ι` and the
sectionwise identity on explicit tensor-power representatives. -/
theorem rationalSectionPullback_tensorPower_of_pointwise
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (k : ℕ)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (ι : ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison X).hom).obj
              (rationalSectionPullbackTarget φ hX hY L)) k).1) ≅
      rationalSectionPullbackTarget φ hX hY
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Y).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing Y.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Y).hom).obj L) k).1))
    (hpointwise : ∀ (r : rationalSectionRepresentative Y L),
      let rPow' : rationalSectionRepresentative Y _ := ⟨r.1, explicitTensorPowerSections L k r⟩
      let rp := rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r
      let rpPow' : rationalSectionRepresentative X _ :=
        ⟨rp.1, explicitTensorPowerSections (rationalSectionPullbackTarget φ hX hY L) k rp⟩
      ∀ (W : (denseOpenEtaleSubcategory X rp.1)ᵒᵖ),
        (rationalSectionRepresentative.pullback φ hX hY _ fPts hfPts hfPtsEq hPullDense rPow').2.1
            (op W.unop) =
          (ι.hom.val.app (op W.unop.1)).hom (rpPow'.2.1 (op W.unop)))
    (s : rationalSection Y L) :
    rationalSectionPullback φ hX hY _ fPts hfPts hfPtsEq hPullDense
        (tensorPowerRationalSection L k s) =
      rationalSectionMapIso ι
        (tensorPowerRationalSection (rationalSectionPullbackTarget φ hX hY L) k
          (rationalSectionPullback φ hX hY L fPts hfPts hfPtsEq hPullDense s)) := by
  refine rationalSection.inductionOn s (fun r => ?_)
  let rPow' : rationalSectionRepresentative Y _ := ⟨r.1, explicitTensorPowerSections L k r⟩
  let rp := rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r
  let rpPow' : rationalSectionRepresentative X _ :=
    ⟨rp.1, explicitTensorPowerSections (rationalSectionPullbackTarget φ hX hY L) k rp⟩
  have hLHS : rationalSectionPullback φ hX hY _ fPts hfPts hfPtsEq hPullDense
        (tensorPowerRationalSection L k (rationalSection.mk r)) =
      rationalSection.mk
        (rationalSectionRepresentative.pullback φ hX hY _ fPts hfPts hfPtsEq hPullDense rPow') :=
    (congrArg (rationalSectionPullback φ hX hY _ fPts hfPts hfPtsEq hPullDense)
      (tensorPowerRationalSection_mk_explicit hY L k r)).trans
      (IntegralSubstack.rationalSectionPullback_quotMk φ hX hY _ fPts hfPts hfPtsEq hPullDense rPow')
  have hRHS : rationalSectionMapIso ι
        (tensorPowerRationalSection (rationalSectionPullbackTarget φ hX hY L) k
          (rationalSectionPullback φ hX hY L fPts hfPts hfPtsEq hPullDense
            (rationalSection.mk r))) =
      rationalSectionMapIso ι (rationalSection.mk rpPow') :=
    congrArg (rationalSectionMapIso ι)
      ((congrArg (tensorPowerRationalSection (rationalSectionPullbackTarget φ hX hY L) k)
        (IntegralSubstack.rationalSectionPullback_quotMk φ hX hY L fPts hfPts hfPtsEq hPullDense r)).trans
        (tensorPowerRationalSection_mk_explicit hX (rationalSectionPullbackTarget φ hX hY L) k rp))
  exact hLHS.trans
    ((rationalSection_mk_eq_mapIso_mk_of_pointwise ι
      (rationalSectionRepresentative.pullback φ hX hY _ fPts hfPts hfPtsEq hPullDense rPow')
      rpPow' (fun x hx => hx) (fun W => hpointwise r W)).trans hRHS.symm)

end OfPointwise

end HodgeAtoms.Stack
