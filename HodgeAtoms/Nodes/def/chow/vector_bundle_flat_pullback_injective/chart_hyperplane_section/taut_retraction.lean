module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_taut_retraction
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- At any test point `y` of `P = P_X(E ⊕ 𝒪_X)` and any point `p ∈ y.base`, the tautological
inclusion `tautologicalInclAtPoint` admits a retraction over some open neighborhood `W` of `p`,
and the tautological line `L_y` is trivial over `W`. -/
theorem projectiveCompletion_tautIncl_local_retraction
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck)
    (p : y.base) :
    let incl := tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
      (stackFiniteLocallyFree_biprod_unit_rank E hE) y
    ∃ (W : TopologicalSpace.OpenNhds p)
      (_ : Nonempty ((Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
          ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ≅
        𝟙_ (Scheme.Opens.toScheme W.val).Modules))
      (ret : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
          ((projectiveCompletionBundle X E).pullback
            (stackProjTestPoint X hX
              (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
              (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
                (stackFiniteLocallyFree_biprod_unit_rank E hE)) y)).obj ⟶
        (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
          ((projectiveCompletionTaut X hX E hE).line.pullback y).obj),
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map incl ≫ ret = 𝟙 _ := by
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let x := stackProjTestPoint X hX F_et hF_et y
  let E_x : FiniteLocallyFreeSheaf y.base :=
    projectiveBundleTestModule hX F_et hF_et (projectiveBundlePoint x)
  let s := stackProjTestSection X hX F_et hF_et y
  let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E_x).obj : y.base.Modules)
  let L₀ : FiniteLocallyFreeSheaf _ :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent E_x))
  obtain ⟨W, ⟨eL⟩, ret₀, hret₀⟩ := scheme_tautIncl_local_retraction E_x s.1 p
  let isoL : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
      ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ≅
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
        ((Scheme.Modules.pullback s.1).obj L₀.obj) :=
    (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s.1 L₀))
  let baseIso : (Scheme.Modules.pullback s.1).obj ((Scheme.Modules.pullback π).obj E_x.obj) ≅
      (F.pullback x).obj :=
    (Scheme.Modules.pullbackComp s.1 π).app E_x.obj ≪≫
      (Scheme.Modules.pullbackCongr s.2).app E_x.obj ≪≫
      (Scheme.Modules.pullbackId y.base).app E_x.obj ≪≫
      (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
        (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x)
  let isoM : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
      ((Scheme.Modules.pullback s.1).obj ((Scheme.Modules.pullback π).obj E_x.obj)) ≅
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj (F.pullback x).obj :=
    (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).mapIso baseIso
  refine ⟨W, ⟨isoL ≪≫ eL⟩, isoM.inv ≫ ret₀ ≫ isoL.inv, ?_⟩
  let G := Scheme.Modules.pullback (Scheme.Opens.ι W.val)
  have hincl_eq : G.map (tautologicalInclAtPoint X hX F hF y) =
      isoL.hom ≫ G.map ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E_x)) ≫
        isoM.hom := by
    have hdef : tautologicalInclAtPoint X hX F hF y =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s.1 L₀) ≫
          ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E_x) ≫ baseIso.hom) := rfl
    exact (congrArg G.map hdef).trans <|
      (G.map_comp _ _).trans <|
        congrArg (isoL.hom ≫ ·) (G.map_comp _ _)
  refine (congrArg (· ≫ (isoM.inv ≫ ret₀ ≫ isoL.inv)) hincl_eq).trans ?_
  calc (isoL.hom ≫
          G.map ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E_x)) ≫ isoM.hom) ≫
          (isoM.inv ≫ ret₀ ≫ isoL.inv)
      = isoL.hom ≫
          (G.map ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E_x)) ≫
            (isoM.hom ≫ isoM.inv ≫ ret₀ ≫ isoL.inv)) := by
          exact (Category.assoc _ _ _).trans <|
            congrArg (isoL.hom ≫ ·) (Category.assoc _ _ _)
    _ = isoL.hom ≫
          (G.map ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E_x)) ≫
            (ret₀ ≫ isoL.inv)) := by
          have hc : isoM.hom ≫ isoM.inv ≫ ret₀ ≫ isoL.inv = ret₀ ≫ isoL.inv :=
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ (ret₀ ≫ isoL.inv)) isoM.hom_inv_id).trans (Category.id_comp _)
          exact congrArg (fun k => isoL.hom ≫
            G.map ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E_x)) ≫ k) hc
    _ = isoL.hom ≫
          ((G.map ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E_x)) ≫ ret₀) ≫
            isoL.inv) := by
          exact congrArg (isoL.hom ≫ ·) (Category.assoc _ _ _).symm
    _ = isoL.hom ≫ (𝟙 _ ≫ isoL.inv) := by
          exact congrArg (fun k => isoL.hom ≫ k ≫ isoL.inv) hret₀
    _ = 𝟙 _ := (congrArg (isoL.hom ≫ ·) (Category.id_comp _)).trans isoL.hom_inv_id

end HodgeAtoms.Stack
