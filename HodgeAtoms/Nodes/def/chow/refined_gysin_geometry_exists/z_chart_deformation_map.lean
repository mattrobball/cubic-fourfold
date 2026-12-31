module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private noncomputable def wL {A B C : SchPseudofunctor.{u}} (f : A ⟶ B) {g h : B ⟶ C}
    (e : g ≅ h) : (f ≫ g) ≅ (f ≫ h) := by
  letI : Category (A ⟶ C) := Pseudofunctor.StrongTrans.homCategory
  exact Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f e

private noncomputable def wR {A B C : SchPseudofunctor.{u}} {f g : A ⟶ B}
    (e : f ≅ g) (h : B ⟶ C) : (f ≫ h) ≅ (g ≫ h) := by
  letI : Category (A ⟶ C) := Pseudofunctor.StrongTrans.homCategory
  exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e h

private noncomputable def assoc {A B C D : SchPseudofunctor.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ D) : ((f ≫ g) ≫ h) ≅ (f ≫ (g ≫ h)) := by
  letI : Category (A ⟶ D) := Pseudofunctor.StrongTrans.homCategory
  exact Bicategory.associator (B := SchPseudofunctor.{u}) f g h

private noncomputable def rightUnit {A B : SchPseudofunctor.{u}} (f : A ⟶ B) :
    (f ≫ 𝟙 B) ≅ f := by
  letI : Category (A ⟶ B) := Pseudofunctor.StrongTrans.homCategory
  exact Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f

theorem exists_chart_deformationComparison
    {K : Type u} [Field K]
    {Y' Y W Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {w : StackOver.Hom W Z}
    (D₀ : StackDeformationSpace i) (D : StackDeformationSpace w)
    (dm : StackOver.Hom D.total D₀.total)
    (hdm_par : dm.left.vcomp D₀.parameter = D.parameter)
    (hdm_proj : Nonempty (@Iso (D.total.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (dm.left.vcomp D₀.projection.left) (D.projection.left.vcomp g.left)))
    {T_Y T_Z : Over (Spec (CommRingCat.of K))}
    {t_Y : StackOver.Hom (schemeOverStack T_Y) Y}
    {t_Z : StackOver.Hom (schemeOverStack T_Z) Z}
    (r : T_Z.left ⟶ T_Y.left)
    (hrover : r ≫ T_Y.hom = T_Z.hom)
    (hTZ : Nonempty (@Iso ((schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap r).vcomp t_Y.left) (t_Z.left.vcomp g.left)))
    (d_Y : Over (𝔸(PUnit.{u + 1}; T_Y.left)))
    (d_Z : Over (𝔸(PUnit.{u + 1}; T_Z.left)))
    (a_Y : StackInGroupoids.Hom (schemeStack d_Y.left) D₀.total.X)
    (ha_Y_cart : IsTwoCartesian a_Y
        (schemeStackMap (d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)))
        D₀.projection.left t_Y.left)
    (ha_Y_par : a_Y.vcomp D₀.parameter =
        schemeStackMap (d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom))
    (a_Z : StackInGroupoids.Hom (schemeStack d_Z.left) D.total.X)
    (ha_Z_cart : IsTwoCartesian a_Z
        (schemeStackMap (d_Z.hom ≫ (𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left)))
        D.projection.left t_Z.left)
    (ha_Z_par : a_Z.vcomp D.parameter =
        schemeStackMap (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} T_Z.hom)) :
    ∃ m : d_Z.left ⟶ d_Y.left,
      m ≫ d_Y.hom = d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} r ∧
      Nonempty (@Iso ((schemeStack d_Z.left).toSchPseudofunctor ⟶ D₀.total.X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory (B := LocallyDiscrete Scheme.{u}ᵒᵖ)
          (C := Cat.{u, u + 1}))
        ((schemeStackMap m).vcomp a_Y) (a_Z.vcomp dm.left)) := by
  let F0 : SchPseudofunctor.{u} := (schemeStack d_Z.left).toSchPseudofunctor
  let F1 : SchPseudofunctor.{u} := D.total.toOver.left.toSchPseudofunctor
  let F2 : SchPseudofunctor.{u} := D₀.total.toOver.left.toSchPseudofunctor
  let FZ : SchPseudofunctor.{u} := Z.toOver.left.toSchPseudofunctor
  let FY : SchPseudofunctor.{u} := Y.toOver.left.toSchPseudofunctor
  let FTZ : SchPseudofunctor.{u} := (schemeStack T_Z.left).toSchPseudofunctor
  let FTY : SchPseudofunctor.{u} := (schemeStack T_Y.left).toSchPseudofunctor
  letI : Category (F0 ⟶ F1) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F1 ⟶ F2) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F2 ⟶ FY) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F0 ⟶ F2) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F1 ⟶ FY) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F0 ⟶ FY) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F0 ⟶ FZ) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FZ ⟶ FY) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F0 ⟶ FTZ) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FTZ ⟶ FZ) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FTZ ⟶ FY) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F0 ⟶ FTY) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FTY ⟶ FY) := Pseudofunctor.StrongTrans.homCategory
  let FdY : SchPseudofunctor.{u} := (schemeStack d_Y.left).toSchPseudofunctor
  let FP : SchPseudofunctor.{u} :=
    TauCeti.Stack.twoFiberProduct.{u + 1, u} D₀.projection.left t_Y.left
  letI : Category (F0 ⟶ FP) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FdY ⟶ FP) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F0 ⟶ FdY) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FdY ⟶ F2) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FdY ⟶ FTY) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FdY ⟶ (schemeOverStack T_Y).toOver.left.toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.homCategory
  letI : Category (F0 ⟶ (schemeOverStack T_Y).toOver.left.toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.homCategory
  let FB : SchPseudofunctor.{u} :=
    (schemeStack (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)))).toSchPseudofunctor
  letI : Category (F0 ⟶ FB) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (FdY ⟶ FB) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F1 ⟶ FB) := Pseudofunctor.StrongTrans.homCategory
  letI : Category (F2 ⟶ FB) := Pseudofunctor.StrongTrans.homCategory
  let pTZ : d_Z.left ⟶ T_Z.left :=
    d_Z.hom ≫ (𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left)
  let pTY : d_Y.left ⟶ T_Y.left :=
    d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)
  let pYfull : d_Y.left ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) :=
    d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom
  let pZfull : d_Z.left ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) :=
    d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} T_Z.hom
  obtain ⟨cellZ⟩ := ha_Z_cart.twoCell
  obtain ⟨hdmIso⟩ := hdm_proj
  obtain ⟨hTZiso⟩ := hTZ
  let fP : F0 ⟶ FTZ := schemeStackMap pTZ
  let fR : FTZ ⟶ FTY := schemeStackMap r
  let tZ : FTZ ⟶ FZ := t_Z.left
  let tY : FTY ⟶ FY := t_Y.left
  let gL : FZ ⟶ FY := g.left
  let d0p : F2 ⟶ FY := D₀.projection.left
  let dp : F1 ⟶ FZ := D.projection.left
  let dmL : F1 ⟶ F2 := dm.left
  let aZ : F0 ⟶ F1 := a_Z
  let a : F0 ⟶ F2 := aZ.vcomp dmL
  let b : F0 ⟶ FTY := schemeStackMap (pTZ ≫ r)
  have hdmIso' : (dmL.vcomp d0p) ≅ (dp.vcomp gL) := hdmIso
  have cellZ' : (aZ.vcomp dp) ≅ (fP.vcomp tZ) := cellZ
  have hTZiso' : (fR.vcomp tY) ≅ (tZ.vcomp gL) := hTZiso
  let e0 : (a.vcomp d0p) ≅ (aZ.vcomp (dmL.vcomp d0p)) := α_ aZ dmL d0p
  let e1 : (aZ.vcomp (dmL.vcomp d0p)) ≅ (aZ.vcomp (dp.vcomp gL)) :=
    wL aZ hdmIso'
  let e2 : (aZ.vcomp (dp.vcomp gL)) ≅ ((aZ.vcomp dp).vcomp gL) :=
    (assoc aZ dp gL).symm
  let e3 : ((aZ.vcomp dp).vcomp gL) ≅ ((fP.vcomp tZ).vcomp gL) :=
    wR cellZ' gL
  let e4 : ((fP.vcomp tZ).vcomp gL) ≅ (fP.vcomp (tZ.vcomp gL)) :=
    α_ fP tZ gL
  let e5 : (fP.vcomp (tZ.vcomp gL)) ≅ (fP.vcomp (fR.vcomp tY)) :=
    wL fP hTZiso'.symm
  let e6 : (fP.vcomp (fR.vcomp tY)) ≅ ((fP.vcomp fR).vcomp tY) :=
    (assoc fP fR tY).symm
  let e7 : ((fP.vcomp fR).vcomp tY) ≅ (b.vcomp tY) :=
    eqToIso (congrArg (fun k => k.vcomp tY) (schemeStackMap_comp_eq pTZ r).symm)
  let e : (a.vcomp d0p) ≅ (b.vcomp tY) := e0 ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6 ≪≫ e7
  obtain ⟨cellY, hcellY⟩ := ha_Y_cart.exists_lift_isEquivalence
  let L : FdY ⟶ FP := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1}
    D₀.projection.left t_Y.left a_Y (schemeStackMap pTY) cellY
  have hL_eqv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (L.app b).toFunctor.IsEquivalence :=
    fun b => hcellY b.as
  letI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (L.app b).toFunctor.IsEquivalence := hL_eqv
  let eqvL := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L
  let ψ0 : F0 ⟶ FP := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1}
    D₀.projection.left t_Y.left a b e
  let ψ : F0 ⟶ FdY := ψ0.vcomp eqvL.inv
  have hψ0L : ψ.vcomp L ≅ ψ0 :=
    (assoc ψ0 eqvL.inv L) ≪≫
      wL ψ0 eqvL.counit ≪≫
      (rightUnit ψ0)
  let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1}
    D₀.projection.left t_Y.left
  let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
    D₀.projection.left t_Y.left
  let lfY : L.vcomp fstP ≅ a_Y :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1}
      D₀.projection.left t_Y.left a_Y (schemeStackMap pTY) cellY
  let lsY : L.vcomp sndP ≅ schemeStackMap pTY :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u, u, u + 1}
      D₀.projection.left t_Y.left a_Y (schemeStackMap pTY) cellY
  let lf0 : ψ0.vcomp fstP ≅ a :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1}
      D₀.projection.left t_Y.left a b e
  let ls0 : ψ0.vcomp sndP ≅ b :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u, u, u + 1}
      D₀.projection.left t_Y.left a b e
  obtain ⟨m, ⟨eψ⟩⟩ := exists_schemeStackMap_iso ψ
  let mM : F0 ⟶ FdY := schemeStackMap m
  let sPTY : FdY ⟶ FTY := schemeStackMap pTY
  let mPTYm : F0 ⟶ FTY := schemeStackMap (m ≫ pTY)
  let pTZRm : F0 ⟶ FTY := schemeStackMap (pTZ ≫ r)
  have eψ' : ψ ≅ mM := eψ
  let aYmap : FdY ⟶ F2 := a_Y
  let aMap : F0 ⟶ F2 := a
  have hmapObj : (mM ≫ aYmap) ≅ aMap :=
    wR eψ'.symm aYmap ≪≫
    wL ψ
      (show aYmap ≅ L ≫ fstP from lfY.symm) ≪≫
    (assoc ψ L fstP).symm ≪≫
    wR hψ0L fstP ≪≫
    (show ψ0 ≫ fstP ≅ aMap from lf0)
  refine ⟨m, ?_, ?_⟩
  · -- projection equality
    have hisosnd : (mM ≫ sPTY) ≅ pTZRm :=
      wR eψ'.symm sPTY ≪≫
      wL ψ (show sPTY ≅ L ≫ sndP from lsY.symm) ≪≫
      (assoc ψ L sndP).symm ≪≫
      wR hψ0L sndP ≪≫
      ls0
    have hcomp : mPTYm ≅ pTZRm := by
      rw [show mPTYm = (mM ≫ sPTY) from schemeStackMap_comp_eq m pTY]
      exact hisosnd
    have hproj : m ≫ pTY = pTZ ≫ r := eq_of_schemeStackMap_iso hcomp
    -- parameter equality
    let sYfull : FdY ⟶ FB := schemeStackMap pYfull
    let sZfull : F0 ⟶ FB := schemeStackMap pZfull
    let mPfull : F0 ⟶ FB := schemeStackMap (m ≫ pYfull)
    let par0 : F2 ⟶ FB := D₀.parameter
    let par : F1 ⟶ FB := D.parameter
    have haYparIso : sYfull ≅ (aYmap ≫ par0) := eqToIso ha_Y_par.symm
    have hdmParIso : (dmL ≫ par0) ≅ par := eqToIso hdm_par
    have haZparIso : (aZ ≫ par) ≅ sZfull := eqToIso ha_Z_par
    have hcompEq : mPfull = (mM ≫ sYfull) := by
      change schemeStackMap (m ≫ pYfull) =
        (schemeStackMap m).vcomp (schemeStackMap pYfull)
      exact schemeStackMap_comp_eq m pYfull
    have hcompIso : mPfull ≅ (mM ≫ sYfull) := eqToIso hcompEq
    have hisopar : mPfull ≅ sZfull :=
      hcompIso ≪≫
      wL mM haYparIso ≪≫
      (assoc mM aYmap par0).symm ≪≫
      wR hmapObj par0 ≪≫
      (assoc aZ dmL par0) ≪≫
      wL aZ hdmParIso ≪≫
      haZparIso
    have hparfull : m ≫ pYfull = pZfull := by
      have hcompPar : schemeStackMap (m ≫ pYfull) ≅ schemeStackMap pZfull := hisopar
      exact eq_of_schemeStackMap_iso hcompPar
    have hpar_over : (m ≫ d_Y.hom) ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom =
        (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} r) ≫
          AffineSpace.map PUnit.{u + 1} T_Y.hom := by
      calc (m ≫ d_Y.hom) ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom
          = m ≫ pYfull := Category.assoc _ _ _
        _ = pZfull := hparfull
        _ = d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} T_Z.hom := rfl
        _ = d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} (r ≫ T_Y.hom) := by rw [hrover]
        _ = d_Z.hom ≫ (AffineSpace.map PUnit.{u + 1} r ≫
              AffineSpace.map PUnit.{u + 1} T_Y.hom) := by
            rw [AffineSpace.map_comp]
        _ = (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} r) ≫
              AffineSpace.map PUnit.{u + 1} T_Y.hom := (Category.assoc _ _ _).symm
    refine AffineSpace.hom_ext ?_ ?_
    · -- projection to the base
      calc (m ≫ d_Y.hom) ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)
          = m ≫ pTY := Category.assoc _ _ _
        _ = pTZ ≫ r := hproj
        _ = (d_Z.hom ≫ (𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left)) ≫ r := rfl
        _ = d_Z.hom ≫ ((𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left) ≫ r) :=
            Category.assoc _ _ _
        _ = d_Z.hom ≫ (AffineSpace.map PUnit.{u + 1} r ≫
              (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)) := by
            rw [AffineSpace.map_over]
        _ = (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} r) ≫
              (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left) :=
            (Category.assoc _ _ _).symm
    · intro i
      have hcoord := congrArg
        (fun f : d_Z.left ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) =>
          f.appTop (AffineSpace.coord (Spec (CommRingCat.of K)) i)) hpar_over
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.map_appTop_coord] at hcoord
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.map_appTop_coord] using hcoord
  · exact ⟨hmapObj⟩

end HodgeAtoms.Stack
