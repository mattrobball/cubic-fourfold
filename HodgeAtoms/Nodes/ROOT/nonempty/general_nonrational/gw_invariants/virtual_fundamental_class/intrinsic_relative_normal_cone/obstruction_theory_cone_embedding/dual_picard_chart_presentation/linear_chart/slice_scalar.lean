module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Sl(" O ", " U ", " d ")" => (SheafOfModules.overFunctor (ringCatSheaf O) U).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  (U : C)
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  (d : Arrow (SheafOfModules.{w} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (R : StructureSheafLinearPicardStack (J.over U) (O.over U)
    Quot(J.over U, O.over U, Sl(O, U, d)))
  (l : QuotientScalarWitness O d.hom L)
  (r : QuotientScalarWitness (O.over U) (Sl(O, U, d)).hom R)
  (g : ((PicardStackDiagram.ofArrow J Arr(O, d)).reindex (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (J.over U) Arr(O.over U, Sl(O, U, d)))
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (J.over U) _))
  (D : SliceTransportData (d := d)
    (Y := Arr(O.over U, Sl(O, U, d)))
    (fun V s => moduleScalar (J := J.over U) (O := (ringCatSheaf O).over U) (Sl(O, U, d)).hom V s)
    (fun V s x W p => moduleScalarGen (J := J.over U) (O := (ringCatSheaf O).over U)
      (Sl(O, U, d)).hom V s x W p) g)

local notation "G(" V ")" => (g.toStrongTrans.app ⟨op V⟩).toFunctor
local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)

/-- The comparison between restricting a scalar multiple and multiplying
a restriction carries each transported generator to the corresponding generator. -/
theorem sliceTransport_scalarIso (V : Over U) (s : O.obj.obj (op V.left)) :
    ∃ sc : L.scalar V.left s ⋙ G(V) ≅ G(V) ⋙ R.scalar V s,
      ∀ (x : sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom V.left)
        (W : Over V) (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
        Sec(sc.hom.app x, W)
          (D.sections.sec V ((L.scalar V.left s).obj x) W
            (Sec((l.chi V.left s).inv.app x, V.iteratedSliceForward.obj W)
              (moduleScalarGen d.hom V.left s x (V.iteratedSliceForward.obj W) p))) =
        Sec((r.chi V s).inv.app (G(V).obj x), W)
          (moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x) W (D.sections.sec V x W p)) := by
  let A : L.scalar V.left s ≅ moduleScalar d.hom V.left s := l.chi V.left s
  let B : R.scalar V s ≅ moduleScalar (Sl(O, U, d)).hom V s := r.chi V s
  let ρ := D.scalarIso V s
  refine ⟨Functor.isoWhiskerRight A G(V) ≪≫ ρ ≪≫ Functor.isoWhiskerLeft G(V) B.symm,
    fun x W p => ?_⟩
  let y := V.iteratedSliceForward.obj W
  let t := moduleScalarGen d.hom V.left s x y p
  let k := moduleScalarGen (Sl(O, U, d)).hom V s (G(V).obj x) W (D.sections.sec V x W p)
  have h : Sec(A.hom.app x, y) (Sec(A.inv.app x, y) t) = t := by
    change Sec(A.inv.app x ≫ A.hom.app x, y) t = t
    rw [A.inv_hom_id_app x]
    rfl
  have h' : Sec(ρ.hom.app x, W) (D.sections.sec V _ W t) = k := by
    have hgen : Sec(ρ.inv.app x, W) k = D.sections.sec V _ W t := D.gen V s x W p
    rw [← hgen]
    change Sec(ρ.inv.app x ≫ ρ.hom.app x, W) k = k
    rw [ρ.inv_hom_id_app x]
    rfl
  exact congrArg (Sec(B.inv.app (G(V).obj x), W))
    ((congrArg (Sec(ρ.hom.app x, W))
      ((D.sections.sec_map V (A.hom.app x) W (Sec(A.inv.app x, y) t)).trans
        (congrArg (D.sections.sec V _ W) h))).trans h')

end HodgeAtoms.Stack
