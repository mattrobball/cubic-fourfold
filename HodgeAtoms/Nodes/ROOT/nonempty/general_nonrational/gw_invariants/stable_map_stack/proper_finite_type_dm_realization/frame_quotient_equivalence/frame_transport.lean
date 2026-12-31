module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked_maps
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps

public section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- Pulling back a frame read through a trivializing isomorphism `b1` agrees with pulling back the
frame and then comparing along the composite map. -/
@[blueprint "HodgeAtoms.Stack.frameAt_comp"]
theorem frameAt_comp {S E T : Scheme.{u}} (π : E ⟶ S) (l : T ⟶ E) (I : Type u) (V : S.Modules)
    (VE : E.Modules) (VT VT' : T.Modules)
    (b1 : (Scheme.Modules.pullback π).obj V ≅ VE)
    (bl : (Scheme.Modules.pullback l).obj VE ⟶ VT') (k : VT' ⟶ VT)
    (bt : (Scheme.Modules.pullback (l ≫ π)).obj V ⟶ VT)
    (φ : SheafOfModules.free (R := E.ringCatSheaf) I ≅ VE)
    (hc : (Scheme.Modules.pullback l).map b1.hom ≫ bl ≫ k =
      (Scheme.Modules.pullbackComp l π).hom.app V ≫ bt) :
    (SheafOfModules.pullbackObjFreeIso l.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback l).map (φ.hom ≫ b1.inv) ≫
          (Scheme.Modules.pullbackComp l π).hom.app V ≫ bt =
      ((SheafOfModules.pullbackObjFreeIso l.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback l).map φ.hom ≫ bl) ≫ k := by
  have hb : (Scheme.Modules.pullback l).map (φ.hom ≫ b1.inv) ≫
      (Scheme.Modules.pullback l).map b1.hom = (Scheme.Modules.pullback l).map φ.hom :=
    ((Scheme.Modules.pullback l).map_comp _ _).symm.trans
      (congrArg (fun m => (Scheme.Modules.pullback l).map m)
        ((Category.assoc _ _ _).trans
          ((congrArg (fun m => φ.hom ≫ m) b1.inv_hom_id).trans (Category.comp_id _))))
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso l.toRingCatSheafHom I).inv ≫ k)
      (Category.assoc _ _ _))).symm
  refine congrArg (fun k => (SheafOfModules.pullbackObjFreeIso l.toRingCatSheafHom I).inv ≫ k) ?_
  refine (congrArg (fun m => (Scheme.Modules.pullback l).map (φ.hom ≫ b1.inv) ≫ m) hc.symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ bl ≫ k) hb)

/-- The pullback of a frame along a composite is the pullback in two steps, followed by the
comparison of the two pullbacks of the sheaf. -/
@[blueprint "HodgeAtoms.Stack.framePull_comp"]
theorem framePull_comp {R S T : Scheme.{u}} (a : S ⟶ T) (b : R ⟶ S) (I : Type u) (V : T.Modules)
    (VS : S.Modules) (VR VR' : R.Modules)
    (βa : (Scheme.Modules.pullback a).obj V ⟶ VS)
    (βb : (Scheme.Modules.pullback b).obj VS ⟶ VR') (k : VR' ⟶ VR)
    (βc : (Scheme.Modules.pullback (b ≫ a)).obj V ⟶ VR)
    (φ : SheafOfModules.free (R := T.ringCatSheaf) I ⟶ V)
    (hc : (Scheme.Modules.pullback b).map βa ≫ βb ≫ k =
      (Scheme.Modules.pullbackComp b a).hom.app V ≫ βc) :
    (SheafOfModules.pullbackObjFreeIso (b ≫ a).toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback (b ≫ a)).map φ ≫ βc =
      ((SheafOfModules.pullbackObjFreeIso b.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback b).map
          ((SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
            (Scheme.Modules.pullback a).map φ ≫ βa) ≫ βb) ≫ k := by
  have h1 := freeIso_inv_comp_pullback_map b a I V φ
  have h3 : (Scheme.Modules.pullback b).map
        ((SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
          (Scheme.Modules.pullback a).map φ ≫ βa) =
      (Scheme.Modules.pullback b).map
        ((SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
          (Scheme.Modules.pullback a).map φ) ≫
        (Scheme.Modules.pullback b).map βa :=
    (congrArg (fun k => (Scheme.Modules.pullback b).map k)
      (Category.assoc _ _ _).symm).trans ((Scheme.Modules.pullback b).map_comp _ _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ βc) h1).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (fun k => (SheafOfModules.pullbackObjFreeIso b.toRingCatSheafHom I).inv ≫ k) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => (Scheme.Modules.pullback b).map
    ((SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
      (Scheme.Modules.pullback a).map φ) ≫ k) hc.symm).trans ?_
  refine Eq.trans ?_ (congrArg (fun m => (m ≫ βb) ≫ k) h3).symm
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

/-- Pulling back a frame commutes with composing it with an isomorphism of the modules, when the
base change maps are natural for it. -/
@[blueprint "HodgeAtoms.Stack.framePull_map"]
theorem framePull_map {S T : Scheme.{u}} (a : T ⟶ S) (I : Type u) (V V' : S.Modules)
    (W W' : T.Modules) (φ : SheafOfModules.free (R := S.ringCatSheaf) I ⟶ V) (f : V ⟶ V')
    (b : (Scheme.Modules.pullback a).obj V ⟶ W) (b' : (Scheme.Modules.pullback a).obj V' ⟶ W')
    (f' : W ⟶ W') (hn : (Scheme.Modules.pullback a).map f ≫ b' = b ≫ f') :
    (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback a).map (φ ≫ f) ≫ b' =
      ((SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback a).map φ ≫ b) ≫ f' := by
  refine (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
    k ≫ b') ((Scheme.Modules.pullback a).map_comp φ f)).trans ?_
  refine (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫ k)
    (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
    (Scheme.Modules.pullback a).map φ ≫ k) hn).trans ?_
  exact (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫ k)
    (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- Pulling back a frame changed by an automorphism of the free module is the pulled-back frame
changed by the pulled-back automorphism. -/
@[blueprint "HodgeAtoms.Stack.framePull_precomp"]
theorem framePull_precomp {S T : Scheme.{u}} (a : T ⟶ S) (I : Type u) (V : S.Modules)
    (W : T.Modules)
    (g : SheafOfModules.free (R := S.ringCatSheaf) I ≅ SheafOfModules.free (R := S.ringCatSheaf) I)
    (g' : SheafOfModules.free (R := T.ringCatSheaf) I ≅
      SheafOfModules.free (R := T.ringCatSheaf) I)
    (φ : SheafOfModules.free (R := S.ringCatSheaf) I ⟶ V)
    (b : (Scheme.Modules.pullback a).obj V ⟶ W)
    (hg : (Scheme.Modules.pullback a).map g.hom ≫
        (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).hom =
      (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).hom ≫ g'.hom) :
    (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback a).map (g.inv ≫ φ) ≫ b =
      g'.inv ≫ (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback a).map φ ≫ b := by
  have h : (Scheme.Modules.pullback a).mapIso g ≪≫
        SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I =
      SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I ≪≫ g' := Iso.ext hg
  have h' : (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback a).map g.inv =
      g'.inv ≫ (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv :=
    congrArg (fun k => k.inv) h
  refine (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫
    k ≫ b) ((Scheme.Modules.pullback a).map_comp g.inv φ)).trans ?_
  refine (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom I).inv ≫ k)
    (Category.assoc _ _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ _) h').trans
    (Category.assoc _ _ _))

/-- If every automorphism of `M` comes from a unique element of `Γ`, then `Γ` acts simply
transitively on the isomorphisms from `M` to `N` by precomposition with the inverse. -/
@[blueprint "HodgeAtoms.Stack.existsUnique_symm_trans_eq"]
theorem existsUnique_symm_trans_eq {C : Type*} [Category C] {Γ : Type*} {M N : C}
    (gl : Γ → (M ≅ M)) (hgl : ∀ α : M ≅ M, ∃! g : Γ, (gl g).hom = α.hom) (φ ψ : M ≅ N) :
    ∃! g : Γ, (gl g).symm ≪≫ ψ = φ := by
  obtain ⟨g, hg, hu⟩ := hgl (ψ ≪≫ φ.symm)
  have key : ∀ g' : Γ, (gl g').symm ≪≫ ψ = φ ↔ (gl g').hom = (ψ ≪≫ φ.symm).hom := by
    intro g'
    constructor
    · intro h
      rw [← h]
      exact (Iso.hom_inv_id_assoc ψ _).symm
    · intro h
      have h' : gl g' = ψ ≪≫ φ.symm := Iso.ext h
      rw [h']
      refine Iso.ext ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun k => φ.hom ≫ k) ψ.inv_hom_id).trans (Category.comp_id _))
  exact ⟨g, (key g).2 hg, fun g' h => hu g' ((key g').1 h)⟩

/-- A universal property of frames read through an isomorphism of modules is the universal
property of the frames. -/
@[blueprint "HodgeAtoms.Stack.existsUnique_frame_of_read"]
theorem existsUnique_frame_of_read {C : Type*} [Category C] {M N N' : C} {Λ : Type*}
    {P : Λ → Prop} (f : ∀ l, P l → (M ≅ N)) (g : ∀ l, P l → (M ≅ N')) (b : N ≅ N')
    (hfg : ∀ l h, (f l h).hom ≫ b.hom = (g l h).hom)
    (hg : ∀ ψ : M ≅ N', ∃! l, ∃ h, g l h = ψ) (φ : M ≅ N) :
    ∃! l, ∃ h, f l h = φ := by
  have iffl : ∀ (l : Λ) (h : P l), f l h = φ ↔ g l h = φ ≪≫ b := by
    intro l h
    constructor
    · intro hh
      exact Iso.ext ((hfg l h).symm.trans (congrArg (fun k => k.hom ≫ b.hom) hh))
    · intro hh
      exact Iso.ext ((cancel_mono b.hom).1 ((hfg l h).trans (congrArg (fun k => k.hom) hh)))
  exact (existsUnique_congr fun l => exists_congr fun h => iffl l h).2 (hg (φ ≪≫ b))

variable {B : Scheme.{u}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- The polarized direct image of a stable map of degree `d` is free of rank `3 d + n - 1` on an
open neighbourhood of every point of the base. -/
@[blueprint "HodgeAtoms.Stack.exists_open_free_directImage"]
theorem exists_open_free_directImage (S : Over B) (v : MarkedMapObject Y.hom S.hom n)
    (hv : PrestableMap.IsStableMap v.of.obj)
    (hdeg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (x : S.left) :
    ∃ U : S.left.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := U.toScheme.ringCatSheaf)
          (ULift.{u} (Fin (3 * d + n - 1))) ≅
        (Scheme.Modules.pullback U.ι).obj
          ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)) := by
  obtain ⟨cov, hcov⟩ := pol.pushforward_locallyFree_rank S v hv hdeg
  obtain ⟨i, y, hy⟩ := cov.exists_eq x
  refine ⟨(cov.f i).opensRange, ⟨y, hy⟩, ?_⟩
  obtain ⟨t⟩ := hcov i
  have hU : (cov.f i).opensRange.ι = (cov.f i).isoOpensRange.inv ≫ cov.f i :=
    (cov.f i).isoOpensRange_inv_comp.symm
  have E : (Scheme.Modules.pullback (cov.f i).opensRange.ι).obj
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) ≅
      SheafOfModules.free (R := (cov.f i).opensRange.toScheme.ringCatSheaf)
        (ULift.{u} (Fin (3 * d + n - 1))) :=
    (Scheme.Modules.pullbackCongr hU).app _ ≪≫
      ((Scheme.Modules.pullbackComp (cov.f i).isoOpensRange.inv (cov.f i)).app _).symm ≪≫
      (Scheme.Modules.pullback (cov.f i).isoOpensRange.inv).mapIso t ≪≫
      SheafOfModules.pullbackObjFreeIso
        (cov.f i).isoOpensRange.inv.toRingCatSheafHom (ULift.{u} (Fin (3 * d + n - 1)))
  exact ⟨E.symm⟩

/-- Polarized base change followed by the transport along a morphism of marked maps is polarized
base change for the target of the morphism. -/
@[blueprint "HodgeAtoms.Stack.polBaseChange_transport"]
theorem polBaseChange_transport {S T : Over B} (a : T ⟶ S)
    (w w' : MarkedMapObject Y.hom T.hom n) (v : MarkedMapObject Y.hom S.hom n) (κ : w ⟶ w')
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _) :
    ∃ (c' : w'.of.obj.curve.total ⟶ v.of.obj.curve.total)
      (hb' : IsPullback c' w'.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
      (hm' : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ c' = a.left ≫ v.of.obj.curve.marking i)
      (hf' : c' ≫ (v.of.obj.map ≫ pullback.fst _ _) = w'.of.obj.map ≫ pullback.fst _ _),
      ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
          (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom) ≫
        (markedTransport pol T w w' κ).hom =
        (pushforwardBaseChange hb'.toCommSq).app (pol.sheaf S v).obj ≫
          (pushforward w'.of.obj.curve.toBase).map
            (pol.pullbackIso a w' v c' hb' hm' hf').hom.hom := by
  have F := markedMapHom_cartesian κ
  have hb' : IsPullback (κ.iso.inv.hom.curve.hom ≫ c) w'.of.obj.curve.toBase
      v.of.obj.curve.toBase a.left := by
    have h := F.1.paste_horiz hb
    change IsPullback _ _ _ (𝟙 T.left ≫ a.left) at h
    rwa [Category.id_comp] at h
  have hm' : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ (κ.iso.inv.hom.curve.hom ≫ c) =
      a.left ≫ v.of.obj.curve.marking i := by
    intro i
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun m => m ≫ c) (F.2.1 i)).trans ?_
    exact (congrArg (fun m => m ≫ c) (Category.id_comp _)).trans (hm i)
  have hf' : (κ.iso.inv.hom.curve.hom ≫ c) ≫ (v.of.obj.map ≫ pullback.fst _ _) =
      w'.of.obj.map ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => κ.iso.inv.hom.curve.hom ≫ m) hf).trans F.2.2.1)
  exact ⟨_, hb', hm', hf',
    markedTransport_post pol a w w' v κ c hb hm hf _ rfl hb' hm' hf'⟩

end HodgeAtoms.Stack
