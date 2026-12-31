module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack_for_fpqc_singleton
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Stack.QuotientStack

namespace HodgeAtoms.Stack.CotangentLocal

variable {U : Scheme.{0}} {A C T : Over U} [GrpObj A] [ModObj A C]
  [hsm : Smooth A.hom] [haf : IsAffineHom A.hom]
set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_cover_projection {E W : Over U} (p : E ⟶ T)
    (y : QuotientStackObj A C T) (i j : W ⟶ E) (h : i ≫ p = j ≫ p) :
    let D := ((quotientSlice A C).toDescentData (fun _ : Unit => p)).obj y
    (D.hom (i₁ := ()) (i₂ := ()) (j ≫ p) i j h rfl).u ≫
        pullback.fst (pullback.snd y.π p) j ≫ pullback.fst y.π p =
      pullback.fst (pullback.snd y.π p) i ≫ pullback.fst y.π p := by
  have hf (q : W ⟶ T) (g : W ⟶ E) (hg : g ≫ p = q) :
      (((quotientSlice A C).mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
        (by rw [← hg]; rfl)).hom.toNatTrans.app y).u ≫
        pullback.fst (pullback.snd y.π p) g ≫ pullback.fst y.π p =
      pullback.fst y.π q := by
    subst q
    change (((quotientSlice A C).mapComp' p.op.toLoc g.op.toLoc
      (p.op.toLoc ≫ g.op.toLoc) rfl).hom.toNatTrans.app y).u ≫
      pullback.fst (pullback.snd y.π p) g ≫ pullback.fst y.π p = _
    rw [Pseudofunctor.mapComp'_eq_mapComp]
    exact pullbackLeftPullbackSndIso_inv_fst y.π p g
  let a := (Cat.Hom.toNatIso ((quotientSlice A C).mapComp' p.op.toLoc i.op.toLoc (j ≫ p).op.toLoc
    (by rw [← h]; rfl))).app y
  let b := (Cat.Hom.toNatIso ((quotientSlice A C).mapComp' p.op.toLoc j.op.toLoc (j ≫ p).op.toLoc rfl)).app y
  have hi : a.hom.u ≫ pullback.fst (pullback.snd y.π p) i ≫ pullback.fst y.π p =
      pullback.fst y.π (j ≫ p) := hf _ _ h
  have hj : b.hom.u ≫ pullback.fst (pullback.snd y.π p) j ≫ pullback.fst y.π p =
      pullback.fst y.π (j ≫ p) := hf _ _ rfl
  have ha : a.inv.u ≫ a.hom.u = 𝟙 _ := congrArg (fun f => f.u) a.inv_hom_id
  intro D
  change (a.inv.u ≫ b.hom.u) ≫ _ = _
  rw [Category.assoc, hj, ← hi, ← Category.assoc, ha, Category.id_comp]

include haf in
set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_ordinary_descent {E : Over U} (p : E ⟶ T)
    [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    (D : (quotientSlice A C).DescentData (fun _ : Unit => p)) :
    let x := D.obj ()
    ∃ (y : QuotientStackObj A C T) (f : x ⟶ pullbackObj p y),
      ∀ {W : Over U} (i j : W ⟶ E) (h : i ≫ p = j ≫ p),
      (D.hom (i₁ := ()) (i₂ := ()) (j ≫ p) i j h rfl).u ≫
          pullback.fst x.π j ≫ f.u ≫ pullback.fst y.π p =
        pullback.fst x.π i ≫ f.u ≫ pullback.fst y.π p := by
  have stk := quotientSlice_isStackFor_fpqc_singleton A C p
  have hs : Presieve.singleton p = Presieve.ofArrows (fun _ : Unit => E) (fun _ => p) := by
    funext Z f
    exact propext ⟨fun h => by cases h; exact Presieve.ofArrows.mk (),
      fun h => by cases h; exact Presieve.singleton_self p⟩
  rw [hs, Pseudofunctor.isStackFor_ofArrows_iff] at stk
  let L := (quotientSlice A C).toDescentData (fun _ : Unit => p)
  letI : L.IsEquivalence := stk
  let y := L.objPreimage D
  let e := (L.objObjPreimageIso D).inv
  let f := e.hom ()
  intro x
  refine ⟨y, f, ?_⟩
  intro W i j h
  let a := (L.obj y).hom (i₁ := ()) (i₂ := ()) (j ≫ p) i j h rfl
  let b := D.hom (i₁ := ()) (i₂ := ()) (j ≫ p) i j h rfl
  have he : (pullbackHom i f).u ≫ a.u = b.u ≫ (pullbackHom j f).u :=
    congrArg (fun t => t.u) (e.comm (i₁ := ()) (i₂ := ()) (j ≫ p) i j h rfl)
  have hf (k : W ⟶ E) : (pullbackHom k f).u ≫ pullback.fst (pullback.snd y.π p) k =
      pullback.fst x.π k ≫ f.u := pullback.lift_fst _ _ _
  have ha : a.u ≫ pullback.fst (pullback.snd y.π p) j ≫ pullback.fst y.π p =
      pullback.fst (pullback.snd y.π p) i ≫ pullback.fst y.π p :=
    quotientSlice_cover_projection p y i j h
  change b.u ≫ _ = _
  rw [← reassoc_of% (hf j), ← Category.assoc, ← he, Category.assoc, ha, reassoc_of% (hf i)]

end HodgeAtoms.Stack.CotangentLocal
