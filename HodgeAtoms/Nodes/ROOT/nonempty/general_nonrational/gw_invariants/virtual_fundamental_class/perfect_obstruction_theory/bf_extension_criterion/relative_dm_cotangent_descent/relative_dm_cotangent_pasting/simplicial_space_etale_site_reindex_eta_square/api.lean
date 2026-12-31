module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_square.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_square.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_exchange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_eta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public import Mathlib.CategoryTheory.Adjunction.Mates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_transport.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_transport.api

/-! # The comparison of vertex inclusions commutes with base change -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

section General

variable {E E' D D' : Type*} [Category E] [Category E'] [Category D] [Category D']
  {A : Type*} [Category A] {T : E' ⥤ D'} {L : E' ⥤ E} {R : D' ⥤ D} {B : E ⥤ D}
  [∀ F : D'ᵒᵖ ⥤ A, R.op.HasPointwiseRightKanExtension F]
  [∀ F : E'ᵒᵖ ⥤ A, L.op.HasPointwiseRightKanExtension F]

/-- The base change map followed by the counit is restriction along the square
followed by the counit. -/
private theorem ranBaseChange_counit (w : TwoSquare T L R B) (P : D'ᵒᵖ ⥤ A) (U : E') :
    (w.op.ranBaseChange.app P).app (op (L.obj U)) ≫
        (L.op.ranCounit.app (T.op ⋙ P)).app (op U) =
      (R.op.ran.obj P).map (w.app U).op ≫ (R.op.ranCounit.app P).app (op (T.obj U)) := by
  have e : ((L.op.ranAdjunction A).homEquiv (B.op ⋙ R.op.ran.obj P) (T.op ⋙ P)).symm
      (w.op.ranBaseChange.app P) =
      ((Functor.RightExtension.mk _ (R.op.ranCounit.app P)).compTwoSquare w.op).hom :=
    Equiv.symm_apply_apply _ _
  have h := congrArg (fun t => t.app (op U))
    (((L.op.ranAdjunction A).homEquiv_counit (X := B.op ⋙ R.op.ran.obj P) (Y := T.op ⋙ P)
      (g := w.op.ranBaseChange.app P)).symm.trans e)
  refine Eq.trans ?_ (h.trans ?_) <;> simp [Functor.RightExtension.compTwoSquare]

/-- Restriction along two compatible vertex maps commutes with the base change map
of right Kan extensions. -/
private theorem ran_vertex_square (w : TwoSquare T L R B)
    (tD : D ⥤ D') (tE : E ⥤ E') (V : E) (mD : R.obj (tD.obj (B.obj V)) ⟶ B.obj V)
    (mE : L.obj (tE.obj V) ⟶ V) (s : T.obj (tE.obj V) ⟶ tD.obj (B.obj V))
    (H : R.map s ≫ mD = w.app (tE.obj V) ≫ B.map mE)
    (P : D'ᵒᵖ ⥤ A) :
    (R.op.ran.obj P).map mD.op ≫
        (R.op.ranCounit.app P).app (op (tD.obj (B.obj V))) ≫ P.map s.op =
      (w.op.ranBaseChange.app P).app (op V) ≫
        (L.op.ran.obj (T.op ⋙ P)).map mE.op ≫
          (L.op.ranCounit.app (T.op ⋙ P)).app (op (tE.obj V)) := by
  have h1 := (R.op.ranCounit.app P).naturality s.op
  have h2 := (w.op.ranBaseChange.app P).naturality mE.op
  have h3 := ranBaseChange_counit w P (tE.obj V)
  have hH := congrArg (fun m => (R.op.ran.obj P).map m.op) H
  simp only [op_comp, Functor.map_comp] at hH
  refine (congrArg (_ ≫ ·) h1.symm).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) h2).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) h3.symm).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ (R.op.ranCounit.app P).app (op (T.obj (tE.obj V)))) hH

end General

section Mate

variable {A B C X : Type*} [Category A] [Category B] [Category C] [Category X]
  {bL : A ⥤ B} {bR : B ⥤ A} {tL vL : B ⥤ X} {tR vR : X ⥤ B}
  {tL' vL' : A ⥤ C} {tR' vR' : C ⥤ A} {cL : C ⥤ X} {cR : X ⥤ C}

/-- The square for inverse images follows from the square for direct images. -/
private theorem inverse_square_of_direct (ab : bL ⊣ bR) (at' : tL ⊣ tR) (av : vL ⊣ vR)
    (at'' : tL' ⊣ tR') (av' : vL' ⊣ vR') (ac : cL ⊣ cR)
    (η : tL ⟶ vL) (ζ : tL' ⟶ vL')
    (c : bL ⋙ vL ≅ vL' ⋙ cL) (q : bL ⋙ tL ≅ tL' ⋙ cL)
    (βc : vR ⋙ bR ≅ cR ⋙ vR') (βq : tR ⋙ bR ≅ cR ⋙ tR')
    (hc : βc.inv = conjugateEquiv (av'.comp ac) (ab.comp av) c.hom)
    (hq : βq.inv = conjugateEquiv (at''.comp ac) (ab.comp at') q.hom)
    (h : Functor.whiskerRight (conjugateEquiv av at' η) bR ≫ βq.hom =
      βc.hom ≫ Functor.whiskerLeft cR (conjugateEquiv av' at'' ζ)) :
    Functor.whiskerLeft bL η ≫ c.hom = q.hom ≫ Functor.whiskerRight ζ cL := by
  apply (conjugateEquiv (av'.comp ac) (ab.comp at')).injective
  rw [← conjugateEquiv_comp (av'.comp ac) (ab.comp av) (ab.comp at'),
    ← conjugateEquiv_comp (av'.comp ac) (at''.comp ac) (ab.comp at'),
    conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight, ← hc, ← hq,
    Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Mate

/-- The conjugate of the comparison of a vertex inclusion with reindexing is
restriction along the projections followed by the direct image of the counit. -/
private theorem reindexEtaNatTrans_conjugate_app (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    (H : Sheaf (topology (G.op ⋙ D)) (Type (u + 1))) :
    (conjugateEquiv (simplicialSpaceEtaleSiteReindexRinged G D).geometric.adj
        (Ringed τ).geometric.adj (reindexEtaNatTrans G D θ τ hτ)).app H =
      (reindexMuNatTrans G D θ τ hτ).app
          ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.R.obj H) ≫
        (Ringed τ).geometric.R.map
          ((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app
              ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.R.obj H) ≫
            (simplicialSpaceEtaleSiteReindexRinged G D).geometric.adj.counit.app H) := by
  rw [conjugateEquiv_apply_app, ← Functor.map_comp]
  refine (Adjunction.homEquiv_unit (Ringed τ).geometric.adj _ _ _).symm.trans ?_
  exact reindexEtaNatTrans_homEquiv G D θ τ hτ _ _ _

/-- Transporting the direct image along an equality of maps of diagrams restricts
sections along the induced equality of charts. -/
private theorem eqToIso_geometricR_hom_app
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {m₁ m₂ : X ⟶ Y} (h : m₁ = m₂)
    (H : Sheaf (topology X) (Type (u + 1))) (V : (SimplicialSpaceEtaleSite Y)ᵒᵖ) :
    ((eqToIso (congrArg (fun m => (Ringed m).geometric.R) h)).hom.app H).hom.app V =
      H.obj.map (eqToHom (congrArg (fun m => (pullbackFunctor m).obj V.unop) h.symm)).op := by
  subst h
  exact (H.obj.map_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of vertex inclusions with reindexing commutes with base change. -/
theorem reindexEtaNatTrans_square (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (θ : 𝟭 SemiSimplexCategory ⟶ G)
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E)
    (τD : G.op ⋙ D ⟶ D) (τE : G.op ⋙ E ⟶ E)
    (hτD : ∀ n, τD.app n = D.map (θ.app n.unop).op)
    (hτE : ∀ n, τE.app n = E.map (θ.app n.unop).op)
    (w : τD ≫ b = Functor.whiskerLeft G.op b ≫ τE)
    (c : Sheaf.RingedToposMorphism.Iso
      ((Ringed b).comp (simplicialSpaceEtaleSiteReindexRinged G D))
      ((simplicialSpaceEtaleSiteReindexRinged G E).comp
        (Ringed (Functor.whiskerLeft G.op b))))
    (hc : c.toGeometricIso.beta = reindexRingedSquareBeta G b)
    (q : Sheaf.RingedToposMorphism.Iso ((Ringed b).comp (Ringed τD))
      ((Ringed τE).comp (Ringed (Functor.whiskerLeft G.op b))))
    (hq : q.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso b τD) (Type (u + 1)) _
          (topology E) (topology D) (topology (G.op ⋙ D))
          (pullbackFunctor_isSiteMorphism b).1
          (pullbackFunctor_isSiteMorphism τD).1
          (pullbackFunctor_isSiteMorphism (τD ≫ b)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso τE (Functor.whiskerLeft G.op b)) (Type (u + 1)) _
          (topology E) (topology (G.op ⋙ E)) (topology (G.op ⋙ D))
          (pullbackFunctor_isSiteMorphism τE).1
          (pullbackFunctor_isSiteMorphism (Functor.whiskerLeft G.op b)).1
          (pullbackFunctor_isSiteMorphism (Functor.whiskerLeft G.op b ≫ τE)).1).symm) :
    Functor.whiskerLeft (Ringed b).geometric.L (reindexEtaNatTrans G D θ τD hτD) ≫
        c.toGeometricIso.alpha.hom =
      q.toGeometricIso.alpha.hom ≫
        Functor.whiskerRight (reindexEtaNatTrans G E θ τE hτE)
          (Ringed (Functor.whiskerLeft G.op b)).geometric.L := by
  have hbeta : ∀ {f g : GeometricMorphism (topology E) (topology (G.op ⋙ D))}
      (t : GeometricMorphism.Iso f g),
      t.beta.inv = conjugateEquiv g.adj f.adj t.alpha.hom := fun t => by
    rw [CategoryTheory.Sheaf.geometricIso_beta_eq_conjugate t]
    rfl
  refine inverse_square_of_direct (Ringed b).geometric.adj (Ringed τD).geometric.adj
    (simplicialSpaceEtaleSiteReindexRinged G D).geometric.adj (Ringed τE).geometric.adj
    (simplicialSpaceEtaleSiteReindexRinged G E).geometric.adj
    (Ringed (Functor.whiskerLeft G.op b)).geometric.adj
    (reindexEtaNatTrans G D θ τD hτD) (reindexEtaNatTrans G E θ τE hτE)
    c.toGeometricIso.alpha q.toGeometricIso.alpha
    c.toGeometricIso.beta q.toGeometricIso.beta (hbeta c.toGeometricIso)
    (hbeta q.toGeometricIso) ?_
  refine NatTrans.ext (funext fun H => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    reindexEtaNatTrans_conjugate_app, reindexEtaNatTrans_conjugate_app, hc, hq]
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun V => ?_)
  let b' := Functor.whiskerLeft G.op b
  let V' := V.unop
  let s : (pullbackFunctor b').obj ((pullbackFunctor τE).obj V') ⟶
      (pullbackFunctor τD).obj ((pullbackFunctor b).obj V') :=
    pullbackSquareApp b τD τE b' w V'
  have hchart : (reindexFunctor G D).map s ≫
        (pullbackReindexSquareNatTrans G D θ τD hτD).app ((pullbackFunctor b).obj V') =
      (reindexPullbackSquareIso G b).hom.app ((pullbackFunctor τE).obj V') ≫
        (pullbackFunctor b).map ((pullbackReindexSquareNatTrans G E θ τE hτE).app V') := by
    have hw : (reindexPullbackSquareIso G b).hom.app ((pullbackFunctor τE).obj V') = 𝟙 _ := by
      rfl
    rw [hw]
    refine Eq.trans ?_ (Category.id_comp _).symm
    have hsr : s.hom.right = 𝟙 _ := pullbackSquareApp_right b τD τE b' w V'
    have hmD : ((pullbackReindexSquareNatTrans G D θ τD hτD).app
          ((pullbackFunctor b).obj V')).hom.left =
        pullbackProj τD ((pullbackFunctor b).obj V') := by rfl
    have hmE : ((pullbackReindexSquareNatTrans G E θ τE hτE).app V').hom.left =
        pullbackProj τE V' := by rfl
    have hright : ((reindexFunctor G D).map s ≫
          (pullbackReindexSquareNatTrans G D θ τD hτD).app ((pullbackFunctor b).obj V')).hom.right =
        ((pullbackFunctor b).map ((pullbackReindexSquareNatTrans G E θ τE hτE).app V')).hom.right := by
      change G.op.map s.hom.right ≫
        ((pullbackReindexSquareNatTrans G D θ τD hτD).app _).hom.right = _
      rw [hsr, CategoryTheory.Functor.map_id]
      refine (Category.id_comp _).trans ?_
      rfl
    refine pullbackChart_map_ext b V' _ _ hright ?_
    have h2 : s.hom.left ≫ pullbackProj τD ((pullbackFunctor b).obj V') ≫ pullbackProj b V' =
        pullbackProj b' ((pullbackFunctor τE).obj V') ≫ pullbackProj τE V' :=
      pullbackSquareApp_proj b τD τE b' w V'
    have h3 := pullbackFunctor_map_proj b
      ((pullbackReindexSquareNatTrans G E θ τE hτE).app V')
    refine Eq.trans ?_ h3.symm
    change (s.hom.left ≫ ((pullbackReindexSquareNatTrans G D θ τD hτD).app
        ((pullbackFunctor b).obj V')).hom.left) ≫ pullbackProj b V' =
      pullbackProj b' ((pullbackFunctor τE).obj V') ≫
        ((pullbackReindexSquareNatTrans G E θ τE hτE).app V').hom.left
    rw [hmD, hmE, Category.assoc]
    exact h2
  have key := ran_vertex_square (A := Type (u + 1)) (T := pullbackFunctor b')
    (L := reindexFunctor G E) (R := reindexFunctor G D) (B := pullbackFunctor b)
    (reindexPullbackSquareIso G b).hom (pullbackFunctor τD) (pullbackFunctor τE) V'
    ((pullbackReindexSquareNatTrans G D θ τD hτD).app ((pullbackFunctor b).obj V'))
    ((pullbackReindexSquareNatTrans G E θ τE hτE).app V') s hchart H.obj
  have hβ : ((@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso b τD) (Type (u + 1)) _
          (topology E) (topology D) (topology (G.op ⋙ D))
          (pullbackFunctor_isSiteMorphism b).1
          (pullbackFunctor_isSiteMorphism τD).1
          (pullbackFunctor_isSiteMorphism (τD ≫ b)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso τE b') (Type (u + 1)) _
          (topology E) (topology (G.op ⋙ E)) (topology (G.op ⋙ D))
          (pullbackFunctor_isSiteMorphism τE).1
          (pullbackFunctor_isSiteMorphism b').1
          (pullbackFunctor_isSiteMorphism (b' ≫ τE)).1).symm).hom.app H).hom.app V =
      H.obj.map s.op := by
    rw [show s = _ from pullbackSquareApp_def b τD τE b' w V']
    change H.obj.map ((pullbackFunctorCompIso b τD).inv.app V').op ≫
        ((eqToIso (congrArg (fun m => (Ringed m).geometric.R) w)).hom.app H).hom.app V ≫
        H.obj.map ((pullbackFunctorCompIso τE b').hom.app V').op = H.obj.map
        ((pullbackFunctorCompIso τE b').hom.app V' ≫
          eqToHom (congrArg (fun m => (pullbackFunctor m).obj V') w.symm) ≫
          (pullbackFunctorCompIso b τD).inv.app V').op
    refine (congrArg (fun z => H.obj.map ((pullbackFunctorCompIso b τD).inv.app V').op ≫ z ≫
      H.obj.map ((pullbackFunctorCompIso τE b').hom.app V').op)
      (eqToIso_geometricR_hom_app w H V)).trans ?_
    rw [← H.obj.map_comp, ← H.obj.map_comp]
    exact congrArg H.obj.map (Category.assoc _ _ _).symm
  have hcD : ∀ Z, ((((reindexFunctor G D).sheafAdjunctionCocontinuous (Type (u + 1))
        (topology (G.op ⋙ D)) (topology D)).counit.app H).hom).app Z =
      (((reindexFunctor G D).op.ranAdjunction (Type (u + 1))).counit.app H.obj).app Z :=
    fun Z => congrArg (fun n => NatTrans.app n Z)
      (CategoryTheory.Functor.sheafAdjunctionCocontinuous_counit_app_hom
        (reindexFunctor G D) (Type (u + 1)) (topology (G.op ⋙ D)) (topology D) H)
  have hcE : ∀ (F : Sheaf (topology (G.op ⋙ E)) (Type (u + 1))) Z,
      ((((reindexFunctor G E).sheafAdjunctionCocontinuous (Type (u + 1))
        (topology (G.op ⋙ E)) (topology E)).counit.app F).hom).app Z =
      (((reindexFunctor G E).op.ranAdjunction (Type (u + 1))).counit.app F.obj).app Z :=
    fun F Z => congrArg (fun n => NatTrans.app n Z)
      (CategoryTheory.Functor.sheafAdjunctionCocontinuous_counit_app_hom
        (reindexFunctor G E) (Type (u + 1)) (topology (G.op ⋙ E)) (topology E) F)
  have hRS : ((reindexRingedSquareBeta G b).hom.app H).hom.app V =
      ((show TwoSquare (pullbackFunctor (Functor.whiskerLeft G.op b)) (reindexFunctor G E)
          (reindexFunctor G D) (pullbackFunctor b) from
        (reindexPullbackSquareIso G b).hom).op.ranBaseChange.app H.obj).app V := by
    rfl
  refine Eq.trans (congrArg (_ ≫ ·) hβ) ?_
  change (((reindexFunctor G D).op.ran.obj H.obj).map
        ((pullbackReindexSquareNatTrans G D θ τD hτD).app ((pullbackFunctor b).obj V')).op ≫
      ((((reindexFunctor G D).sheafAdjunctionCocontinuous (Type (u + 1))
        (topology (G.op ⋙ D)) (topology D)).counit.app H).hom).app
        (op ((pullbackFunctor τD).obj ((pullbackFunctor b).obj V')))) ≫ H.obj.map s.op = _
  rw [hcD]
  refine (Category.assoc _ _ _).trans (key.trans ?_)
  change _ = ((reindexRingedSquareBeta G b).hom.app H).hom.app V ≫
    ((reindexFunctor G E).op.ran.obj ((pullbackFunctor b').op ⋙ H.obj)).map
        ((pullbackReindexSquareNatTrans G E θ τE hτE).app V').op ≫
      ((((reindexFunctor G E).sheafAdjunctionCocontinuous (Type (u + 1))
        (topology (G.op ⋙ E)) (topology E)).counit.app
          ((Ringed b').geometric.R.obj H)).hom).app (op ((pullbackFunctor τE).obj V'))
  rw [hRS, hcE]
  rfl

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
