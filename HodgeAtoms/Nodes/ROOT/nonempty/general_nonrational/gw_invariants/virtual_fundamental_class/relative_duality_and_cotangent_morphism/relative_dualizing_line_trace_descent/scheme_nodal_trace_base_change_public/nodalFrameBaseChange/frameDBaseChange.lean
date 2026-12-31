module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusVectPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.pullbackSquareTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.transport.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Version of `pullbackFrameRestrict_chain` requiring only the commutativity equalities of the
squares. -/
theorem pullbackFrameRestrict_chain_of_eq
    {X X' A A' C P : Scheme.{u}}
    (k : X ⟶ C) (i : C ⟶ P) (q : X ⟶ A) (a : A ⟶ P)
    (Q : X' ⟶ X) (J : A' ⟶ A) (q' : X' ⟶ A')
    (hqa : Q ≫ q = q' ≫ J)
    (sq : k ≫ i = q ≫ a)
    (sq' : (Q ≫ k) ≫ i = q' ≫ (J ≫ a))
    {T : P.Modules}
    (t : (pullback a).obj T ≅ 𝟙_ A.Modules)
    {D : C.Modules} (c0 : D ≅ (pullback i).obj T) :
    let t' : (pullback (J ≫ a)).obj T ≅ 𝟙_ A'.Modules := pullbackFrameRestrict J a t
    let e : (pullback k).obj D ≅ 𝟙_ X.Modules :=
      (pullback k).mapIso c0 ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sq).app T ≪≫
        ((pullbackComp q a).app T).symm ≪≫ (pullback q).mapIso t ≪≫ pullbackObjUnitIso q
    let e' : (pullback (Q ≫ k)).obj D ≅ 𝟙_ X'.Modules :=
      (pullback (Q ≫ k)).mapIso c0 ≪≫
        (pullbackComp (Q ≫ k) i).app T ≪≫ (pullbackCongr sq').app T ≪≫
        ((pullbackComp q' (J ≫ a)).app T).symm ≪≫ (pullback q').mapIso t' ≪≫
        pullbackObjUnitIso q'
    e' = pullbackFrameRestrict Q k e := by
  intro t' e e'
  apply Iso.ext
  have ha : Q ≫ q ≫ a = q' ≫ J ≫ a := by rw [← Category.assoc, hqa, Category.assoc]
  have key := frameChain_chase (pullbackComp k i ≪≫ pullbackCongr sq)
    (pullbackComp q a ≪≫ pullbackCongr rfl)
    (pullbackComp Q k ≪≫ pullbackCongr rfl)
    (pullbackComp (Q ≫ k) i ≪≫ pullbackCongr sq')
    (pullbackComp Q (q ≫ a) ≪≫ pullbackCongr ha)
    (pullbackComp Q q ≪≫ pullbackCongr hqa)
    (pullbackComp (q' ≫ J) a ≪≫ pullbackCongr (Category.assoc _ _ _))
    (pullbackComp q' J ≪≫ pullbackCongr rfl)
    (pullbackComp J a ≪≫ pullbackCongr rfl)
    (pullbackComp q' (J ≫ a) ≪≫ pullbackCongr rfl)
    (pullbackComp_congr_assoc Q k i rfl sq ha sq' T)
    (pullbackComp_congr_assoc Q q a hqa rfl ha (Category.assoc _ _ _) T)
    (pullbackComp_congr_assoc q' J a rfl rfl rfl (Category.assoc _ _ _) T)
    (pullbackObjUnitIso q).hom (pullbackObjUnitIso J).hom (pullbackObjUnitIso Q).hom
    (pullbackObjUnitIso q').hom (pullbackObjUnitIso (q' ≫ J)).hom
    (pullbackComp_congr_unit Q q hqa)
    (pullbackComp_congr_unit q' J rfl) c0.hom t.hom
  have hr {V W : Scheme.{u}} (f : V ⟶ W) : pullbackCongr (rfl : f = f) = Iso.refl _ := by
    simp [pullbackCongr]
  simp only [hr, Iso.trans_refl] at key
  simpa [t', e, e', pullbackFrameRestrict_eq] using key

/-- Pure pullback-coherence middle step for a commuting cube of schemes. -/
theorem pullbackSquare_cube_mid
    {X X' A A' C C' P P' : Scheme.{u}}
    (k : X ⟶ C) (i : C ⟶ P) (a : A ⟶ P)
    (k' : X' ⟶ C') (i' : C' ⟶ P') (q' : X' ⟶ A') (a' : A' ⟶ P')
    (g' : C' ⟶ C) (h : P' ⟶ P) (Q : X' ⟶ X) (J : A' ⟶ A)
    (ek : k' ≫ g' = Q ≫ k) (sqi : g' ≫ i = i' ≫ h)
    (sq' : k' ≫ i' = q' ≫ a') (sqa : a' ≫ h = J ≫ a)
    (w0 : (Q ≫ k) ≫ i = q' ≫ (J ≫ a)) (T : P.Modules) :
    (pullback k').map ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi).hom.app T) ≫
      (pullbackComp k' i').hom.app ((pullback h).obj T) ≫
      (pullbackCongr sq').hom.app ((pullback h).obj T) ≫
      (pullbackComp q' a').inv.app ((pullback h).obj T) ≫
      (pullback q').map ((pullbackComp a' h).hom.app T ≫ (pullbackCongr sqa).hom.app T) =
    (pullbackComp k' g').hom.app ((pullback i).obj T) ≫
      (pullbackCongr ek).hom.app ((pullback i).obj T) ≫
      (pullbackComp (Q ≫ k) i).hom.app T ≫
      (pullbackCongr w0).hom.app T ≫
      (pullbackComp q' (J ≫ a)).inv.app T := by
  have w1 : k' ≫ (i' ≫ h) = q' ≫ (J ≫ a) := by
    rw [← Category.assoc, sq', Category.assoc, sqa]
  have w2 : (k' ≫ i') ≫ h = q' ≫ (J ≫ a) := by
    rw [sq', Category.assoc, sqa]
  have w3 : (q' ≫ a') ≫ h = q' ≫ (J ≫ a) := by
    rw [Category.assoc, sqa]
  have hr {V W : Scheme.{u}} (f : V ⟶ W) : pullbackCongr (rfl : f = f) = Iso.refl _ := by
    simp [pullbackCongr]
  have a1 := pullbackComp_congr_assoc k' g' i ek sqi w1 w0 T
  have a2 := pullbackComp_congr_assoc k' i' h rfl rfl w1 w2 T
  have a3 := pullbackComp_congr_assoc q' a' h rfl sqa (rfl : q' ≫ (J ≫ a) = q' ≫ (J ≫ a)) w3 T
  simp only [hr, Iso.trans_refl, Iso.trans_hom, NatTrans.comp_app] at a1 a2 a3
  have a2' : (pullback k').map ((pullbackComp i' h).inv.app T) ≫
      (pullbackComp k' i').hom.app ((pullback h).obj T) =
      (pullbackComp k' (i' ≫ h)).hom.app T ≫ (pullbackCongr w1).hom.app T ≫
        (pullbackCongr w2).inv.app T ≫ (pullbackComp (k' ≫ i') h).inv.app T := by
    rw [← cancel_epi ((pullback k').map ((pullbackComp i' h).hom.app T))]
    rw [← (pullback k').map_comp_assoc, Iso.hom_inv_id_app, (pullback k').map_id, Category.id_comp]
    have ha := congrArg (· ≫ (pullbackCongr w2).inv.app T ≫
      (pullbackComp (k' ≫ i') h).inv.app T) a2
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app] at ha
    change _ = (pullbackComp k' i').hom.app ((pullback h).obj T) ≫ 𝟙 _ at ha
    rw [Category.comp_id] at ha
    exact ha.symm
  have a3' : (pullbackComp q' a').inv.app ((pullback h).obj T) ≫
      (pullback q').map ((pullbackComp a' h).hom.app T ≫ (pullbackCongr sqa).hom.app T) =
      (pullbackComp (q' ≫ a') h).hom.app T ≫ (pullbackCongr w3).hom.app T ≫
        (pullbackComp q' (J ≫ a)).inv.app T := by
    have ha := congrArg (fun m => (pullbackComp q' a').inv.app ((pullback h).obj T) ≫ m ≫
      (pullbackComp q' (J ≫ a)).inv.app T) a3
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at ha
    change (pullbackComp q' a').inv.app ((pullback h).obj T) ≫
        (pullback q').map ((pullbackComp a' h).hom.app T ≫ (pullbackCongr sqa).hom.app T) ≫ 𝟙 _ = _ at ha
    rw [Category.comp_id] at ha
    exact ha
  have hmid_h : (pullbackCongr w2).inv.app T ≫ (pullbackComp (k' ≫ i') h).inv.app T ≫
      (pullbackCongr sq').hom.app ((pullback h).obj T) ≫
      (pullbackComp (q' ≫ a') h).hom.app T ≫ (pullbackCongr w3).hom.app T = 𝟙 _ := by
    have hsq' : ∀ {u v : X' ⟶ P'} (eu : u = v)
        (hwu : u ≫ h = q' ≫ (J ≫ a)) (hwv : v ≫ h = q' ≫ (J ≫ a)),
        (pullbackCongr hwu).inv.app T ≫ (pullbackComp u h).inv.app T ≫
          (pullbackCongr eu).hom.app ((pullback h).obj T) ≫
          (pullbackComp v h).hom.app T ≫ (pullbackCongr hwv).hom.app T = 𝟙 _ := by
      intro u v eu hwu hwv
      subst eu
      have hcongr_rfl : (pullbackCongr (rfl : u = u)).hom.app ((pullback h).obj T) =
          𝟙 ((pullback h ⋙ pullback u).obj T) := by
        simp [pullbackCongr]
      rw [hcongr_rfl, Category.id_comp, Iso.inv_hom_id_app_assoc (pullbackComp u h),
        Iso.inv_hom_id_app (pullbackCongr hwu)]
    exact hsq' sq' w2 w3
  have hsqi_eq : (Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi).hom.app T =
      ((pullbackComp g' i).hom.app T ≫ (pullbackCongr sqi).hom.app T) ≫
        (pullbackComp i' h).inv.app T := by
    change (pullbackComp g' i).hom.app T ≫ (pullbackCongr sqi).hom.app T ≫
        (pullbackComp i' h).inv.app T = _
    rw [Category.assoc]
  calc
    (pullback k').map ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi).hom.app T) ≫
        (pullbackComp k' i').hom.app ((pullback h).obj T) ≫
        (pullbackCongr sq').hom.app ((pullback h).obj T) ≫
        (pullbackComp q' a').inv.app ((pullback h).obj T) ≫
        (pullback q').map ((pullbackComp a' h).hom.app T ≫ (pullbackCongr sqa).hom.app T)
      = (pullback k').map ((pullbackComp g' i).hom.app T ≫ (pullbackCongr sqi).hom.app T) ≫
          ((pullback k').map ((pullbackComp i' h).inv.app T) ≫
            (pullbackComp k' i').hom.app ((pullback h).obj T)) ≫
          (pullbackCongr sq').hom.app ((pullback h).obj T) ≫
          ((pullbackComp q' a').inv.app ((pullback h).obj T) ≫
            (pullback q').map ((pullbackComp a' h).hom.app T ≫ (pullbackCongr sqa).hom.app T)) := by
          rw [hsqi_eq, (pullback k').map_comp]
          simp only [Category.assoc]
    _ = (pullback k').map ((pullbackComp g' i).hom.app T ≫ (pullbackCongr sqi).hom.app T) ≫
          (pullbackComp k' (i' ≫ h)).hom.app T ≫ (pullbackCongr w1).hom.app T ≫
          ((pullbackCongr w2).inv.app T ≫ (pullbackComp (k' ≫ i') h).inv.app T ≫
            (pullbackCongr sq').hom.app ((pullback h).obj T) ≫
            (pullbackComp (q' ≫ a') h).hom.app T ≫ (pullbackCongr w3).hom.app T) ≫
          (pullbackComp q' (J ≫ a)).inv.app T := by
          rw [a2', a3']
          simp only [Category.assoc]
    _ = ((pullback k').map ((pullbackComp g' i).hom.app T ≫ (pullbackCongr sqi).hom.app T) ≫
          (pullbackComp k' (i' ≫ h)).hom.app T ≫ (pullbackCongr w1).hom.app T) ≫
          (pullbackComp q' (J ≫ a)).inv.app T := by
          rw [hmid_h, Category.id_comp]
          simp only [Category.assoc]
    _ = (pullbackComp k' g').hom.app ((pullback i).obj T) ≫
          (pullbackCongr ek).hom.app ((pullback i).obj T) ≫
          (pullbackComp (Q ≫ k) i).hom.app T ≫
          (pullbackCongr w0).hom.app T ≫
          (pullbackComp q' (J ≫ a)).inv.app T := by
          rw [a1]
          simp only [Category.assoc]

/-- Cube coherence for the differential chart frame under base change: given compatible
identifications `c0 : D ≅ i^* T` and `c0' : D' ≅ i'^* T'` intertwined by `detD` and `θT`,
the base-changed chart frame equals the square-transported restricted frame. -/
theorem pullbackFrameBaseChange_chain
    {X X' A A' C C' P P' : Scheme.{u}}
    (k : X ⟶ C) (i : C ⟶ P) (q : X ⟶ A) (a : A ⟶ P)
    (k' : X' ⟶ C') (i' : C' ⟶ P') (q' : X' ⟶ A') (a' : A' ⟶ P')
    (g' : C' ⟶ C) (h : P' ⟶ P) (Q : X' ⟶ X) (J : A' ⟶ A)
    (ek : k' ≫ g' = Q ≫ k) (sqi : g' ≫ i = i' ≫ h)
    (sqk : k ≫ i = q ≫ a) (sq' : k' ≫ i' = q' ≫ a')
    (sqa : a' ≫ h = J ≫ a) (hqa : Q ≫ q = q' ≫ J)
    {T : P.Modules} {T' : P'.Modules} (θT : (pullback h).obj T ≅ T')
    {D : C.Modules} {D' : C'.Modules} (detD : (pullback g').obj D ≅ D')
    (c0 : D ≅ (pullback i).obj T) (c0' : D' ≅ (pullback i').obj T')
    (hc0 : detD.hom ≫ c0'.hom =
      (pullback g').map c0.hom ≫
        (Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi).hom.app T ≫
        (pullback i').map θT.hom)
    (t : (pullback a).obj T ≅ 𝟙_ A.Modules) :
    let t' : (pullback a').obj T' ≅ 𝟙_ A'.Modules :=
      pullbackSquareTransport sqa θT ≪≫ pullbackFrameRestrict J a t
    let e : (pullback k).obj D ≅ 𝟙_ X.Modules :=
      (pullback k).mapIso c0 ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sqk).app T ≪≫
        ((pullbackComp q a).app T).symm ≪≫ (pullback q).mapIso t ≪≫ pullbackObjUnitIso q
    let e' : (pullback k').obj D' ≅ 𝟙_ X'.Modules :=
      (pullback k').mapIso c0' ≪≫
        (pullbackComp k' i').app T' ≪≫ (pullbackCongr sq').app T' ≪≫
        ((pullbackComp q' a').app T').symm ≪≫ (pullback q').mapIso t' ≪≫ pullbackObjUnitIso q'
    e' = pullbackSquareTransport ek detD ≪≫ pullbackFrameRestrict Q k e := by
  intro t' e e'
  have w0 : (Q ≫ k) ≫ i = q' ≫ (J ≫ a) := by
    rw [Category.assoc, sqk, ← Category.assoc, hqa, Category.assoc]
  have hres := pullbackFrameRestrict_chain_of_eq k i q a Q J q' hqa sqk w0 t c0
  rw [← hres]
  apply Iso.ext
  have : IsIso ((pullback k').map detD.hom) := ((pullback k').mapIso detD).isIso_hom
  rw [← cancel_epi ((pullback k').map detD.hom)]
  have hL_det : (pullback k').map detD.hom ≫ (pullbackSquareTransport ek detD).hom =
      (pullbackComp k' g').hom.app D ≫ (pullbackCongr ek).hom.app D := by
    rw [pullbackSquareTransport_eq]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
    rw [← (pullback k').map_comp_assoc, Iso.hom_inv_id, (pullback k').map_id, Category.id_comp]
  have hR_c0 : (pullbackComp k' g').hom.app D ≫ (pullbackCongr ek).hom.app D ≫
      (pullback (Q ≫ k)).map c0.hom =
      (pullback k').map ((pullback g').map c0.hom) ≫
        (pullbackComp k' g').hom.app ((pullback i).obj T) ≫
        (pullbackCongr ek).hom.app ((pullback i).obj T) := by
    have n1 := (pullbackComp k' g').hom.naturality c0.hom
    have n2 := (pullbackCongr ek).hom.naturality c0.hom
    simp only [Functor.comp_map] at n1 n2
    rw [← n2, ← Category.assoc, ← n1, Category.assoc]
  have hmid := pullbackSquare_cube_mid k i a k' i' q' a' g' h Q J ek sqi sq' sqa w0 T
  have hθ_push : (pullback k').map ((pullback i').map θT.hom) ≫
      (pullbackComp k' i').hom.app T' ≫ (pullbackCongr sq').hom.app T' ≫
      (pullbackComp q' a').inv.app T' ≫ (pullback q').map t'.hom =
      (pullbackComp k' i').hom.app ((pullback h).obj T) ≫
        (pullbackCongr sq').hom.app ((pullback h).obj T) ≫
        (pullbackComp q' a').inv.app ((pullback h).obj T) ≫
        (pullback q').map ((pullbackComp a' h).hom.app T ≫ (pullbackCongr sqa).hom.app T) ≫
        (pullback q').map (pullbackFrameRestrict J a t).hom := by
    have n1 := (pullbackComp k' i').hom.naturality θT.hom
    have n2 := (pullbackCongr sq').hom.naturality θT.hom
    have n3 := (pullbackComp q' a').inv.naturality θT.hom
    simp only [Functor.comp_map] at n1 n2 n3
    rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% n3]
    rw [← (pullback q').map_comp]
    dsimp only [t']
    rw [pullbackSquareTransport_eq]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
    rw [← (pullback a').map_comp_assoc, Iso.hom_inv_id, (pullback a').map_id, Category.id_comp]
    simp only [(pullback q').map_comp, Category.assoc]
  dsimp only [e']
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  rw [← Category.assoc ((pullback k').map detD.hom) ((pullbackSquareTransport ek detD).hom),
    hL_det]
  simp only [Category.assoc]
  rw [reassoc_of% hR_c0]
  rw [← (pullback k').map_comp_assoc, hc0]
  simp only [(pullback k').map_comp, Category.assoc]
  rw [reassoc_of% hθ_push]
  rw [reassoc_of% hmid]

end HodgeAtoms
