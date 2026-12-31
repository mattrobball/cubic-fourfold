module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.scheme_frame
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

variable {S : Scheme.{0}} {M : StackOver S} {T : Over S} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)

set_option backward.isDefEq.respectTransparency false in
/-- The trivial torsor gives a classifying map strictly unchanged by the group action. -/
theorem frameConstantClassifyingMap (D : Grp (Over S))
    [IsAffineHom D.X.hom] [Smooth D.X.hom] :
    ∃ g : StackOver.Hom M (quotientStackOver D.X (Over.mk (𝟙 S))),
      (groupSchemeActionProjectionPseudofunctor T M).vcomp g.left = a.smul.vcomp g.left := by
  let c := quotientAtlasMap D.X (Over.mk (𝟙 S))
  obtain ⟨r⟩ := frameAtlasOverBase D
  have h : ∀ (U : Scheme) (x : M.X.toSchPseudofunctor.obj ⟨op U⟩),
      (quotientStackOver D.X (Over.mk (𝟙 S))).str
        (((M.toBase.vcomp c).app ⟨op U⟩).toFunctor.obj x) = M.str x := by
    intro U x
    exact hom_eq (yoneda.obj S)
      ((r.hom.as.app ⟨op U⟩).toNatTrans.app ((M.toBase.app ⟨op U⟩).toFunctor.obj x))
  refine ⟨StackOver.Hom.mk' (M.toBase.vcomp c) h, ?_⟩
  change (groupSchemeActionProjectionPseudofunctor T M).vcomp (M.toBase.vcomp c) =
    a.smul.vcomp (M.toBase.vcomp c)
  rw [← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc, a.smul_over]
  rfl

/-- Whiskering a transport between stack maps gives the transport between their composites. -/
theorem frameAtlasWhiskerEqToHom {A B C : StackInGroupoids.{0}}
    (k : StackInGroupoids.Hom A B) {f g : StackInGroupoids.Hom B C} (h : f = g) :
    Pseudofunctor.StrongTrans.whiskerLeft k
      (eqToHom (C := B.toSchPseudofunctor ⟶ C.toSchPseudofunctor) h) =
    eqToHom (C := A.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      (congrArg (fun l => k.vcomp l) h) :=
  Bicategory.whiskerLeft_eqToHom (B := SchPseudofunctor.{0}) k h

set_option backward.isDefEq.respectTransparency false in
/-- A strictly invariant classifying map equips its smooth atlas of frames with a coherent equivariant structure. -/
theorem frameClassOfInvariantMap (D : Grp (Over S))
    [IsAffineHom D.X.hom] [Smooth D.X.hom]
    (g : StackOver.Hom M (quotientStackOver D.X (Over.mk (𝟙 S))))
    (h : (groupSchemeActionProjectionPseudofunctor T M).vcomp g.left = a.smul.vcomp g.left)
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (hc : IsTwoCartesian (A := schemeStack p.U) (B := schemeStack S) (C := M.X)
        (D := (quotientStackOver D.X (Over.mk (𝟙 S))).X)
        (p.map.vcomp M.toBase) p.map (quotientAtlasMap D.X (Over.mk (𝟙 S))) g.left) :
    Nonempty (EquivariantFrameClassifyingMap (M := M) a p) := by
  refine ⟨{ D := D, g := g, cart := hc, lin := eqToIso h, unit := ?_, mult := ?_ }⟩
  · exact frameAtlasWhiskerEqToHom a.unitMap h
  · simp only [eqToIso.hom, frameAtlasWhiskerEqToHom, eqToHom_trans]

/-- Any group action on a stack equivalent to a quasi-affine scheme admits a quasi-affine smooth equivariant frame torsor affine over the stack. -/
theorem frameAtlasOfSchemelike (D : Grp (Over S))
    [IsAffineHom D.X.hom] [Smooth D.X.hom] {V : Scheme}
    (e : StackInGroupoids.Hom (schemeStack V) M.X) (he : e.IsFiberwiseEquiv)
    [V.IsQuasiAffine] :
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (EquivariantFrameClassifyingMap (M := M) a p) := by
  obtain ⟨g,hg⟩ := frameConstantClassifyingMap (M := M) a D
  obtain ⟨U,p,hU,hc⟩ := frameSquareOfScheme (M := M) D g e he
  obtain ⟨hs,ht,ha⟩ := frameAtlasOfCartesian (M := M) D p g hc
  let z : SmoothAtlas M.X.toSchPseudofunctor := ⟨U,p,hs,ht⟩
  exact ⟨z,hU,ha,frameClassOfInvariantMap (M := M) a D g hg z hc⟩

end HodgeAtoms
