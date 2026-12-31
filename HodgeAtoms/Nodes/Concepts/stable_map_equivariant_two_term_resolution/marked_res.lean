module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system_frames

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {B : Scheme.{0}} {Y G S T : Over B} {n : ℕ} {I : Type}
  {M : MarkedModuleSystem Y n}

/-- Restriction of a module frame along a fibre arrow to a pullback is given by base change along the resulting cartesian map of curves. -/
theorem frameMarkedResHom (M : MarkedModuleSystem Y n) {a : S ⟶ T}
    {X : MarkedMapObject Y.hom T.hom n} {U : MarkedMapObject Y.hom S.hom n}
    (f : U ⟶ (markedMapPull Y.hom n a).obj X)
    (h : IsIso (M.map (.ofPull a X)))
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X)
    (ψ : SheafOfModules.free (R := S.left.ringCatSheaf) I ≅ M.obj S U)
    (e : M.pushFrame f ψ = M.pullFrame a X h φ) :
    ∃ c : MarkedCartesianMap a U X, c.hom = f.iso.hom.hom.curve.hom ≫ pullback.fst X.of.obj.curve.toBase a.left ∧
      ψ.hom = (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback a.left).map φ.hom ≫ M.map c := by
  let d := (MarkedCartesianMap.ofHom (Y := Y) (Groupoid.inv f)).comp (MarkedCartesianMap.ofPull a X)
  let c : MarkedCartesianMap a U X := ⟨d.hom, by simpa using d.square,
    fun i => by simpa using d.marking i, d.target⟩
  have hc : c.hom = (Groupoid.inv f).iso.inv.hom.curve.hom ≫ (MarkedCartesianMap.ofPull a X).hom :=
    (MarkedCartesianMap.comp_hom _ _).trans (congrArg (· ≫ _) (MarkedCartesianMap.ofHom_hom _))
  refine ⟨c, hc.trans ?_, ?_⟩
  · rw [MarkedCartesianMap.ofPull_hom]
    rfl
  have eq := congrArg Iso.hom e
  rw [M.pushFrame_hom, M.pullFrame_hom] at eq
  have z := congrArg (fun t => t ≫ M.transport (Groupoid.inv f)) eq
  simp only [Category.assoc, ← M.transport_comp, Groupoid.comp_inv, M.transport_id,
    Category.comp_id, M.map_transport (Groupoid.inv f) _ _ hc] at z
  exact z

/-- In a commuting base change square, transporting a frame by the inverse isomorphism before restriction agrees with transporting it afterwards. -/
theorem frameIsoBaseChangeSquare {A D : Type*} [Category* A] [Category* D] (F : A ⥤ D)
    {U X Y : A} {V X' Y' : D} (α : V ⟶ F.obj U) (φ : U ≅ X) (ψ : V ≅ X') (ψ' : V ≅ Y')
    (i : Y ≅ X) (j : Y' ≅ X') (c : F.obj X ⟶ X') (d : F.obj Y ⟶ Y')
    (nat : F.map i.hom ≫ c = d ≫ j.hom)
    (h : ψ.hom = α ≫ F.map φ.hom ≫ c)
    (k : ψ'.hom = α ≫ F.map (φ ≪≫ i.symm).hom ≫ d) :
    ψ ≪≫ j.symm = ψ' := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.comp_inv_eq, h, k, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, ← nat, ← F.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

variable [GrpObj G] [ModObj G Y] (W : FrameModuleLift G M)
  {C : PointedPrestableFamily S.left n} {D : PointedPrestableFamily T.left n}

/-- Two cartesian arrows between translated curves with the same underlying morphism give a commuting square of module maps. -/
theorem frameModuleLiftSquare {a : S ⟶ T} {g : T ⟶ G} {h : S ⟶ G} (hg : a ≫ g = h)
    {x y : FrameCurvePoint Y T D} {u v : FrameCurvePoint Y S C}
    (e : FrameCurvePoint.Moves g x y) (e' : FrameCurvePoint.Moves h u v)
    (c : MarkedCartesianMap a u.marked x.marked) (d : MarkedCartesianMap a v.marked y.marked)
    (he : d.hom = c.hom) :
    (Scheme.Modules.pullback a.left).map (W.iso g x y e).hom ≫ M.map c =
      M.map d ≫ (W.iso h u v e').hom := by
  have hv : c.hom ≫ y.target.left = v.target.left := by rw [← he]; exact d.target
  have nat := W.natural hg e e' c.hom c.square c.marking c.target hv
  let d' : MarkedCartesianMap a v.marked y.marked := ⟨c.hom,c.square,c.marking,hv⟩
  change (Scheme.Modules.pullback a.left).map (W.iso g x y e).hom ≫ M.map c =
    M.map d' ≫ (W.iso h u v e').hom at nat
  rw [show d' = d from MarkedCartesianMap.ext he.symm] at nat
  exact nat

/-- Translating a frame by a module linearization commutes with restriction along corresponding fibre arrows inducing the same map on the curves. -/
theorem frameMarkedNatural {a : S ⟶ T} {g : T ⟶ G} {h : S ⟶ G} (hg : a ≫ g = h)
    {x y : FrameCurvePoint Y T D} {u v : FrameCurvePoint Y S C}
    (e : FrameCurvePoint.Moves g x y) (e' : FrameCurvePoint.Moves h u v)
    (f : u.marked ⟶ (markedMapPull Y.hom n a).obj x.marked)
    (j : v.marked ⟶ (markedMapPull Y.hom n a).obj y.marked)
    (hj : j.iso.hom.hom.curve.hom ≫ pullback.fst D.toBase a.left =
      f.iso.hom.hom.curve.hom ≫ pullback.fst D.toBase a.left)
    (hx : IsIso (M.map (.ofPull a x.marked))) (hy : IsIso (M.map (.ofPull a y.marked)))
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T x.marked)
    (ψ : SheafOfModules.free (R := S.left.ringCatSheaf) I ≅ M.obj S u.marked)
    (ψ' : SheafOfModules.free (R := S.left.ringCatSheaf) I ≅ M.obj S v.marked)
    (ex : M.pushFrame f ψ = M.pullFrame a x.marked hx φ)
    (ey : M.pushFrame j ψ' = M.pullFrame a y.marked hy (φ ≪≫ (W.iso g x y e).symm)) :
    ψ ≪≫ (W.iso h u v e').symm = ψ' := by
  obtain ⟨c,hc,H⟩ := frameMarkedResHom M f hx φ ψ ex
  obtain ⟨d,hd,K⟩ := frameMarkedResHom M j hy _ ψ' ey
  have he : d.hom = c.hom := hd.trans (hj.trans hc.symm)
  have nat := frameModuleLiftSquare W hg e e' c d he
  exact frameIsoBaseChangeSquare (Scheme.Modules.pullback a.left)
    (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).inv φ ψ ψ'
    (W.iso g x y e) (W.iso h u v e') (M.map c) (M.map d) nat H K

end HodgeAtoms
