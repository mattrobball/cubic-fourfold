module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_j_hom_laws
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open _root_.CategoryTheory.Pseudofunctor.CoGrothendieck (ι forget cartesianLift)
open _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (forgetComp)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "z(" L ")" => scalarZeroSection L

set_option backward.isDefEq.respectTransparency false in
/-- Component equation for the zero-section comparison: the composite of the
pulled-back comparison isomorphism with the zero-section restriction
comparison in the source totalization equals the composite of the induced
zero-section restriction comparison, the total-stack restriction comparison
and the pushed comparison isomorphism in the target totalization. -/
@[blueprint "total_stack_scalar_comparison_zero_modification_fibre"]
theorem totalStackScalarComparison_zero_modification_fibre :
    ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (x : X.obj T),
      (totalStackZeroComparisonApp LP LQ F U ((X.map f).toFunctor.obj x)).hom ≫
          (scalarZeroRestrictionApp LQ f.as.unop x).hom =
        (((totalStackMorphism F.toStrongTrans).app U).toFunctor.map
            ((scalarZeroRestrictionApp LP f.as.unop x).hom) ≫
          (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop
            ((z(LP)).app T |>.toFunctor.obj x)).hom) ≫
          ((totalStack Q).map f).toFunctor.map
            ((totalStackZeroComparisonApp LP LQ F T x).hom) := by
  intro T U f x
  letI := LP.monoidal
  letI := LQ.monoidal
  letI := LP.symmetric
  letI := LQ.symmetric
  letI := F.braided
  letI := (LP.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ}
    (f : c ⟶ d), (P.map f).toFunctor.Monoidal)
  letI := (LQ.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ}
    (f : c ⟶ d), (Q.map f).toFunctor.Monoidal)
  let x' := (X.map f.as.unop.op.toLoc).toFunctor.obj x
  let c := cartesianLift (F := X) x f.as.unop
  let FU := (F.toStrongTrans.app ⟨op ((ι X U.as.unop).obj x')⟩).toFunctor
  let FT := (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor
  let Pc := (P.map c.op.toLoc).toFunctor
  let Qc := (Q.map c.op.toLoc).toFunctor
  let αc := Cat.Hom.toNatIso (F.toStrongTrans.naturality c.op.toLoc)
  -- The unit equation in the target fibre at the pulled-back point.
  have hD : Functor.OplaxMonoidal.η FU ≫ Functor.LaxMonoidal.ε Qc =
      FU.map (Functor.LaxMonoidal.ε Pc) ≫
        (αc.app (MonoidalCategoryStruct.tensorUnit _)).hom ≫
        Qc.map (Functor.OplaxMonoidal.η FT) := by
    have hmono := F.naturalityMonoidal c.op.toLoc
    letI := hmono
    have key : (Functor.LaxMonoidal.ε FU ≫ FU.map (Functor.LaxMonoidal.ε Pc)) ≫
        (αc.app (MonoidalCategoryStruct.tensorUnit _)).hom =
      Functor.LaxMonoidal.ε Qc ≫ Qc.map (Functor.LaxMonoidal.ε FT) := by
      have h := hmono.unit
      simp only [Functor.LaxMonoidal.comp_ε] at h
      change (Functor.LaxMonoidal.ε FU ≫ FU.map (Functor.LaxMonoidal.ε Pc)) ≫
          (F.toStrongTrans.naturality c.op.toLoc).hom.toNatTrans.app
            (MonoidalCategoryStruct.tensorUnit _) =
        Functor.LaxMonoidal.ε Qc ≫ Qc.map (Functor.LaxMonoidal.ε FT)
      exact h
    have eB : Functor.LaxMonoidal.ε FU ≫ Functor.OplaxMonoidal.η FU =
        𝟙 _ := by
      simpa only [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] using
        (Iso.hom_inv_id (Functor.Monoidal.εIso FU))
    have eA : Functor.LaxMonoidal.ε FT ≫ Functor.OplaxMonoidal.η FT =
        𝟙 _ := by
      simpa only [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] using
        (Iso.hom_inv_id (Functor.Monoidal.εIso FT))
    have eAQ : Qc.map (Functor.LaxMonoidal.ε FT) ≫
        Qc.map (Functor.OplaxMonoidal.η FT) = 𝟙 _ := by
      calc
        Qc.map (Functor.LaxMonoidal.ε FT) ≫
            Qc.map (Functor.OplaxMonoidal.η FT) =
          Qc.map (Functor.LaxMonoidal.ε FT ≫ Functor.OplaxMonoidal.η FT) :=
            (Functor.map_comp Qc _ _).symm
        _ = Qc.map (𝟙 _) := congrArg Qc.map eA
        _ = 𝟙 _ := Qc.map_id _
    have hLeft : Functor.LaxMonoidal.ε FU ≫
        (Functor.OplaxMonoidal.η FU ≫ Functor.LaxMonoidal.ε Qc) =
          Functor.LaxMonoidal.ε Qc := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun g => g ≫ Functor.LaxMonoidal.ε Qc) eB).trans
          (Category.id_comp (Functor.LaxMonoidal.ε Qc)))
    have hRight : Functor.LaxMonoidal.ε FU ≫
        (FU.map (Functor.LaxMonoidal.ε Pc) ≫
          (αc.app (MonoidalCategoryStruct.tensorUnit _)).hom ≫
          Qc.map (Functor.OplaxMonoidal.η FT)) = Functor.LaxMonoidal.ε Qc := by
      have hAssoc : Functor.LaxMonoidal.ε FU ≫
          (FU.map (Functor.LaxMonoidal.ε Pc) ≫
            ((αc.app (MonoidalCategoryStruct.tensorUnit _)).hom ≫
              Qc.map (Functor.OplaxMonoidal.η FT))) =
          ((Functor.LaxMonoidal.ε FU ≫ FU.map (Functor.LaxMonoidal.ε Pc)) ≫
            (αc.app (MonoidalCategoryStruct.tensorUnit _)).hom) ≫
              Qc.map (Functor.OplaxMonoidal.η FT) := by
        exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
      have hKey' := congrArg (fun k => k ≫ Qc.map (Functor.OplaxMonoidal.η FT)) key
      have hFinish : (Functor.LaxMonoidal.ε Qc ≫ Qc.map (Functor.LaxMonoidal.ε FT)) ≫
            Qc.map (Functor.OplaxMonoidal.η FT) = Functor.LaxMonoidal.ε Qc := by
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun k => Functor.LaxMonoidal.ε Qc ≫ k) eAQ).trans
            (Category.comp_id _))
      exact hAssoc.trans (hKey'.trans hFinish)
    refine (cancel_epi (Functor.LaxMonoidal.ε FU)).mp ?_
    exact hLeft.trans hRight.symm
  have hunit :
      (Functor.Monoidal.εIso
        ((F.toStrongTrans.app
          ⟨op ((ι X U.as.unop).obj ((X.map f.as.unop.op.toLoc).toFunctor.obj x))⟩).toFunctor)).inv ≫
        (Functor.Monoidal.εIso
          ((Q.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor)).hom =
      ((F.toStrongTrans.app
          ⟨op ((ι X U.as.unop).obj ((X.map f.as.unop.op.toLoc).toFunctor.obj x))⟩).toFunctor.map
          (Functor.Monoidal.εIso
            ((P.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor)).hom ≫
        ((Cat.Hom.toNatIso
            (F.toStrongTrans.naturality
              (cartesianLift (F := X) x f.as.unop).op.toLoc)).app
          (MonoidalCategoryStruct.tensorUnit _)).hom ≫
        ((Q.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor.map
          (Functor.Monoidal.εIso
            ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor)).inv)) := by
    simp only [Functor.Monoidal.εIso_inv, Functor.Monoidal.εIso_hom]
    exact hD
  -- Component API: each comparison is a fibre inclusion applied to a fibre arrow.
  have hZeroU : (totalStackZeroComparisonApp LP LQ F U ((X.map f).toFunctor.obj x)).hom =
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        (Functor.Monoidal.εIso
          ((F.toStrongTrans.app
            ⟨op ((ι X U.as.unop).obj ((X.map f.as.unop.op.toLoc).toFunctor.obj x))⟩).toFunctor)).inv) := rfl
  have hZeroT : (totalStackZeroComparisonApp LP LQ F T x).hom =
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (Functor.Monoidal.εIso
          ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor)).inv) := rfl
  have hScalQ : (scalarZeroRestrictionApp LQ f.as.unop x).hom =
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        (Functor.Monoidal.εIso
          ((Q.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor)).hom) := rfl
  have hScalP : (scalarZeroRestrictionApp LP f.as.unop x).hom =
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp P)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        (Functor.Monoidal.εIso
          ((P.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor)).hom) := rfl
  have hRestr : (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop
        ((z(LP)).app T |>.toFunctor.obj x)).hom =
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        (((Cat.Hom.toNatIso
            (F.toStrongTrans.naturality
              (cartesianLift (F := X) x f.as.unop).op.toLoc)).app
          (MonoidalCategoryStruct.tensorUnit _)).hom)) := rfl
  -- Vertical restriction: total-stack restriction commutes with fibre inclusions.
  have hVert : ∀ {p q : Q.obj ⟨op ((ι X T.as.unop).obj x)⟩} (u : p ⟶ q),
      (totalStackMap Q f.as.unop).map
          ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map u) =
        ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
            ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
          ((Q.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor.map u)) := by
    intro p q u
    apply totalStackJHom_cancel (Q := Q) f.as.unop
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).obj q)
    rw [totalStackMap_map]
    erw [totalStackJHom_mapHom (Q := Q) f.as.unop
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map u)]
    erw [totalStackJHom_ι Q T.as.unop x u]
    erw [cartesianLift_comp_ι_map (G := Q)
      (f := cartesianLift (F := X) x f.as.unop) u]
    erw [← totalStackJHom_ι Q U.as.unop
      ((X.map f.as.unop.op.toLoc).toFunctor.obj x)
      ((Q.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor.map u)]
    rfl
  have hFactor1 : (((totalStackMorphism F.toStrongTrans).app U).toFunctor.map
        ((scalarZeroRestrictionApp LP f.as.unop x).hom)) =
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        (((F.toStrongTrans.app
            ⟨op ((ι X U.as.unop).obj ((X.map f.as.unop.op.toLoc).toFunctor.obj x))⟩).toFunctor.map
          (Functor.Monoidal.εIso
            ((P.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor)).hom))) := by
    show (Pseudofunctor.CoGrothendieck.map
          ((ι X U.as.unop).op.toPseudofunctor.whiskerLeft F.toStrongTrans)).map
        ((scalarZeroRestrictionApp LP f.as.unop x).hom) =
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        (((F.toStrongTrans.app
            ⟨op ((ι X U.as.unop).obj ((X.map f.as.unop.op.toLoc).toFunctor.obj x))⟩).toFunctor.map
          (Functor.Monoidal.εIso
            ((P.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor)).hom)))
    rw [hScalP]
    exact cgMap_ι_map _ _
  have hFactor3 : (((totalStack Q).map f).toFunctor.map
        ((totalStackZeroComparisonApp LP LQ F T x).hom)) =
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        (((Q.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor.map
          (Functor.Monoidal.εIso
            ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor)).inv))) := by
    show (totalStackMap Q f.as.unop).map
        ((totalStackZeroComparisonApp LP LQ F T x).hom) =
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        (((Q.map (cartesianLift (F := X) x f.as.unop).op.toLoc).toFunctor.map
          (Functor.Monoidal.εIso
            ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor)).inv)))
    rw [hZeroT]
    exact hVert ((Functor.Monoidal.εIso
      ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor)).inv)
  have hInclusionComp :
      ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
        ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
          (Functor.Monoidal.εIso FU).inv) ≫
        ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
          ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
            (Functor.Monoidal.εIso Qc).hom) =
      (ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
        ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map
        ((Functor.Monoidal.εIso FU).inv ≫ (Functor.Monoidal.εIso Qc).hom) := by
    exact ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
      ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map_comp _ _).symm
  rw [hZeroU, hScalQ]
  erw [hInclusionComp,
    congrArg (fun k => (ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
      ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map k) hunit]
  erw [((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
      ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map_comp _ _),
    ((ι ((ι X U.as.unop).op.toPseudofunctor.comp Q)
      ((X.map f.as.unop.op.toLoc).toFunctor.obj x)).map_comp _ _),
    hFactor1, hRestr, hFactor3]
  exact (Category.assoc _ _ _).symm

end HodgeAtoms.Stack
