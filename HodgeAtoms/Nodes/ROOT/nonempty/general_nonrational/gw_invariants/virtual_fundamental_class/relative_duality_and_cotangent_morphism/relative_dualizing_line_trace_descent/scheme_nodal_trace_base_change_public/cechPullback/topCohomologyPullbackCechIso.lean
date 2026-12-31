module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.ShortComplex.Injective
public import TauCeti.CategoryTheory.Limits.Lattice
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Leray
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.Topology.Sheaves.Cech.Basic
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Leray.Basic

public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

namespace HodgeAtoms

universe u

/-- The Čech-to-sheaf comparison is compatible with pullback along a morphism of topological
spaces. For an open cover `U` of `X` for which `G` has no higher cohomology on the finite
intersections of members of `U`, and similarly for `F` on the preimage cover, the pullback on
sheaf cohomology along `g` intertwines the Leray isomorphisms for the two covers: the map on
Čech cohomology induced by a map `G ⟶ g_* F`, transported along the comparison
`Č(g⁻¹U, F) ≅ Č(U, g⁻¹F)` of Čech complexes, matches pullback on cohomology followed by the map
induced by the adjoint `g* G ⟶ F`. -/
theorem topCohomologyPullbackCechIso {X Y : TopCat.{u}} (g : Y ⟶ X) {ι : Type u}
    (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (hG : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (G.H' (k + 1) (s.inf U)))
    (hF : ∀ s : Finset ι, s.Nonempty → ∀ k,
      Subsingleton (F.H' (k + 1) (s.inf fun i ↦ (Opens.map g).obj (U i))))
    (hU' : ⨆ i, (Opens.map g).obj (U i) = ⊤)
    (χ : G ⟶ (Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) |>.obj F)
    (n : ℕ) :
    HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map χ.hom ≫
          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
            fun _ _ ↦ inferInstance).inv) n ≫
      (TauCeti.Topology.homologyCechComplexIsoH (fun i ↦ (Opens.map g).obj (U i)) hU' F hF n).hom =
    (TauCeti.Topology.homologyCechComplexIsoH U hU G hG n).hom ≫
      AddCommGrpCat.ofHom
        ((CategoryTheory.Sheaf.H.map
            ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F).symm χ) n).comp
          (CategoryTheory.Sheaf.H.pullback
            ((Opens.map g).sheafPullback AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
            ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
              (AddCommGrpCat.of (ULift ℤ))).inv G n)) := by
  induction n generalizing G F hG hF χ with
  | zero =>
    have hQG := TauCeti.Topology.quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top U hU G
    rw [TauCeti.Topology.homologyCechComplexIsoH_zero U hU G hG,
      TauCeti.Topology.homologyCechComplexIsoH_zero (fun i ↦ (Opens.map g).obj (U i)) hU' F hF,
      ← cancel_epi (HomologicalComplex.homologyMap
        (cechAugmentation U isTerminalTop G.obj) 0)]
    have hce : cechAugmentation U isTerminalTop
          ((((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj F).obj) ≫
          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
            fun _ _ ↦ inferInstance).inv =
        cechAugmentation (fun i ↦ (Opens.map g).obj (U i)) isTerminalTop F.obj := by
      have hcomp := TauCeti.CategoryTheory.cechAugmentation_comp_cechComplexCompIso_hom
        (Opens.map g) U F.obj (fun _ _ ↦ inferInstance) isTerminalTop isTerminalTop
      change cechAugmentation U isTerminalTop ((Opens.map g).op ⋙ F.obj) ≫
          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
            fun _ _ ↦ inferInstance).inv =
        cechAugmentation (fun i ↦ (Opens.map g).obj (U i)) isTerminalTop F.obj
      rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    let hofull : AddCommGrpCat.of (CategoryTheory.Sheaf.H G 0) ⟶
          AddCommGrpCat.of (CategoryTheory.Sheaf.H F 0) :=
      AddCommGrpCat.ofHom
        ((CategoryTheory.Sheaf.H.map
            ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F).symm χ) 0).comp
          (CategoryTheory.Sheaf.H.pullback
            ((Opens.map g).sheafPullback AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
            ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
              (AddCommGrpCat.of (ULift ℤ))).inv G 0))
    have hmate : χ.hom.app (op ⊤) ≫
          AddCommGrpCat.ofHom ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddMonoidHom) =
        AddCommGrpCat.ofHom ((CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop).symm.toAddMonoidHom) ≫
          hofull := by
      ext x
      have hpull := (CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback
        (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y)
        (Opens.map g) isTerminalTop isTerminalTop G
        ((CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop).symm x))
      rw [AddEquiv.apply_symm_apply] at hpull
      have hmap := (CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop
        ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F).symm χ)
        ((CategoryTheory.Sheaf.H.pullback ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                      ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                      (AddCommGrpCat.of (ULift ℤ))).inv G 0)
          ((CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop).symm x))).symm
      have hmap2 := hmap.trans (congrArg
        (CategoryTheory.ConcreteCategory.hom (((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F).symm χ).hom.app (op ⊤))) hpull)
      have hpush : χ.hom.app (op ⊤) x =
          ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F).symm χ).hom.app (op ⊤) ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).unit.app G).hom.app (op ⊤) x) := by
        have hd : χ = (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).unit.app G) ≫
            (((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
                (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F).symm χ)) :=
          (Equiv.apply_symm_apply ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F)) χ).symm
        nth_rewrite 1 [hd]
        simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
          Functor.sheafPushforwardContinuous_map_hom_app, TopologicalSpace.Opens.map_top]
        exact CategoryTheory.ConcreteCategory.comp_apply _ _ _
      have hL : AddCommGrpCat.Hom.hom (χ.hom.app (op ⊤) ≫
            AddCommGrpCat.ofHom ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddMonoidHom)) x =
          (CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm (χ.hom.app (op ⊤) x) := rfl
      have hR : CategoryTheory.ConcreteCategory.hom
            (AddCommGrpCat.ofHom ((CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop).symm.toAddMonoidHom) ≫
              hofull) x =
          ((CategoryTheory.Sheaf.H.map ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F).symm χ) 0))
            ((CategoryTheory.Sheaf.H.pullback ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                    ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                    (AddCommGrpCat.of (ULift ℤ))).inv G 0)
                ((CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop).symm x)) := rfl
      rw [hL, hR]
      rw [hpush.trans hmap2.symm]
      exact AddEquiv.symm_apply_apply _ _
    have h1 : cechAugmentation U isTerminalTop G.obj ≫
          ((cechComplexFunctor U).map χ.hom ≫
            (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
              fun _ _ ↦ inferInstance).inv) =
        (CochainComplex.single₀ AddCommGrpCat.{u}).map (χ.hom.app (op ⊤)) ≫
          cechAugmentation (fun i ↦ (Opens.map g).obj (U i)) isTerminalTop F.obj := by
      calc cechAugmentation U isTerminalTop G.obj ≫
            ((cechComplexFunctor U).map χ.hom ≫
              (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                fun _ _ ↦ inferInstance).inv)
          = (cechAugmentation U isTerminalTop G.obj ≫
              (cechComplexFunctor U).map χ.hom) ≫
              (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                fun _ _ ↦ inferInstance).inv := (Category.assoc _ _ _).symm
        _ = ((CochainComplex.single₀ AddCommGrpCat.{u}).map (χ.hom.app (op ⊤)) ≫
              cechAugmentation U isTerminalTop
                ((((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj F).obj)) ≫
              (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                fun _ _ ↦ inferInstance).inv := by
            rw [cechAugmentation_naturality U isTerminalTop G.obj χ.hom]
        _ = (CochainComplex.single₀ AddCommGrpCat.{u}).map (χ.hom.app (op ⊤)) ≫
              (cechAugmentation U isTerminalTop
                ((((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj F).obj) ≫
                (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                  fun _ _ ↦ inferInstance).inv) := Category.assoc _ _ _
        _ = (CochainComplex.single₀ AddCommGrpCat.{u}).map (χ.hom.app (op ⊤)) ≫
              cechAugmentation (fun i ↦ (Opens.map g).obj (U i)) isTerminalTop F.obj := by
            rw [hce]
    have h2 : HomologicalComplex.homologyMap
          (cechAugmentation U isTerminalTop G.obj) 0 ≫
          HomologicalComplex.homologyMap
            ((cechComplexFunctor U).map χ.hom ≫
              (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                fun _ _ ↦ inferInstance).inv) 0 ≫
            (TauCeti.Topology.homologyZeroCechIso
              (fun i ↦ (Opens.map g).obj (U i)) hU' F).hom =
        HomologicalComplex.homologyMap
          ((CochainComplex.single₀ AddCommGrpCat.{u}).map (χ.hom.app (op ⊤))) 0 ≫
          HomologicalComplex.homologyMap
            (cechAugmentation (fun i ↦ (Opens.map g).obj (U i)) isTerminalTop F.obj) 0 ≫
            (TauCeti.Topology.homologyZeroCechIso
              (fun i ↦ (Opens.map g).obj (U i)) hU' F).hom := by
      have e1 := HomologicalComplex.homologyMap_comp (cechAugmentation U isTerminalTop G.obj)
        ((cechComplexFunctor U).map χ.hom ≫
          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
            fun _ _ ↦ inferInstance).inv) 0
      rw [h1] at e1
      have e2 := HomologicalComplex.homologyMap_comp
        ((CochainComplex.single₀ AddCommGrpCat.{u}).map (χ.hom.app (op ⊤)))
        (cechAugmentation (fun i ↦ (Opens.map g).obj (U i)) isTerminalTop F.obj) 0
      rw [e2] at e1
      rw [show (HomologicalComplex.homologyMap (cechAugmentation U isTerminalTop G.obj) 0 ≫
            HomologicalComplex.homologyMap
              ((cechComplexFunctor U).map χ.hom ≫
                (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                  fun _ _ ↦ inferInstance).inv) 0 ≫
            (TauCeti.Topology.homologyZeroCechIso
              (fun i ↦ (Opens.map g).obj (U i)) hU' F).hom) =
          ((HomologicalComplex.homologyMap (cechAugmentation U isTerminalTop G.obj) 0 ≫
            HomologicalComplex.homologyMap
              ((cechComplexFunctor U).map χ.hom ≫
                (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                  fun _ _ ↦ inferInstance).inv) 0) ≫
            (TauCeti.Topology.homologyZeroCechIso
              (fun i ↦ (Opens.map g).obj (U i)) hU' F).hom) from (Category.assoc _ _ _).symm]
      rw [← e1]
      exact Category.assoc _ _ _
    have h3 : HomologicalComplex.homologyMap
          (cechAugmentation (fun i ↦ (Opens.map g).obj (U i)) isTerminalTop F.obj) 0 ≫
        (TauCeti.Topology.homologyZeroCechIso
          (fun i ↦ (Opens.map g).obj (U i)) hU' F).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (F.obj.obj (op ⊤))).hom ≫
        (CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddCommGrpIso.hom :=
      TauCeti.Topology.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom _ hU' F
    have h3' : HomologicalComplex.homologyMap
          (cechAugmentation (fun i ↦ (Opens.map g).obj (U i)) isTerminalTop F.obj) 0 ≫
        (TauCeti.Topology.homologyZeroCechIso
          (fun i ↦ (Opens.map g).obj (U i)) hU' F).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (F.obj.obj (op ⊤))).hom ≫
        AddCommGrpCat.ofHom
          ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddMonoidHom) := by
      rw [h3, AddEquiv.toAddCommGrpIso_hom]
    have h4 : HomologicalComplex.homologyMap
          (cechAugmentation U isTerminalTop G.obj) 0 ≫
        (TauCeti.Topology.homologyZeroCechIso U hU G).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (G.obj.obj (op ⊤))).hom ≫
        (CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop).symm.toAddCommGrpIso.hom :=
      TauCeti.Topology.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom _ hU G
    have h5 : HomologicalComplex.homologyMap
          ((CochainComplex.single₀ AddCommGrpCat.{u}).map (χ.hom.app (op ⊤))) 0 ≫
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
            (F.obj.obj (op ⊤))).hom =
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
          (G.obj.obj (op ⊤))).hom ≫ χ.hom.app (op ⊤) :=
      HomologicalComplex.singleObjHomologySelfIso_hom_naturality (ComplexShape.up ℕ) 0
        (χ.hom.app (op ⊤))
    have chunkL : HomologicalComplex.homologyMap
          (cechAugmentation U isTerminalTop G.obj) 0 ≫
          HomologicalComplex.homologyMap
            ((cechComplexFunctor U).map χ.hom ≫
              (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                fun _ _ ↦ inferInstance).inv) 0 ≫
            (TauCeti.Topology.homologyZeroCechIso
              (fun i ↦ (Opens.map g).obj (U i)) hU' F).hom =
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
          (G.obj.obj (op ⊤))).hom ≫ χ.hom.app (op ⊤) ≫
          AddCommGrpCat.ofHom
            ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddMonoidHom) :=
      h2.trans ((congrArg (fun m ↦ HomologicalComplex.homologyMap
        ((CochainComplex.single₀ AddCommGrpCat.{u}).map (χ.hom.app (op ⊤))) 0 ≫ m) h3').trans
      (((Category.assoc _ _ _).symm).trans
        (((congrArg (fun m ↦ m ≫ AddCommGrpCat.ofHom
            ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddMonoidHom)) h5)).trans
          (Category.assoc _ _ _))))
    have chunkR : HomologicalComplex.homologyMap
          (cechAugmentation U isTerminalTop G.obj) 0 ≫
          (TauCeti.Topology.homologyZeroCechIso U hU G).hom ≫ hofull =
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
          (G.obj.obj (op ⊤))).hom ≫ χ.hom.app (op ⊤) ≫
          AddCommGrpCat.ofHom
            ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddMonoidHom) := by
      calc HomologicalComplex.homologyMap
            (cechAugmentation U isTerminalTop G.obj) 0 ≫
            (TauCeti.Topology.homologyZeroCechIso U hU G).hom ≫ hofull
          = (HomologicalComplex.homologyMap (cechAugmentation U isTerminalTop G.obj) 0 ≫
              (TauCeti.Topology.homologyZeroCechIso U hU G).hom) ≫ hofull :=
            (Category.assoc _ _ _).symm
        _ = (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
              (G.obj.obj (op ⊤))).hom ≫
            AddCommGrpCat.ofHom
              ((CategoryTheory.Sheaf.H.equiv₀ G isTerminalTop).symm.toAddMonoidHom) ≫ hofull := by
            rw [h4, AddEquiv.toAddCommGrpIso_hom, Category.assoc]
        _ = (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
              (G.obj.obj (op ⊤))).hom ≫
            χ.hom.app (op ⊤) ≫
              AddCommGrpCat.ofHom
                ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddMonoidHom) :=
            congrArg (fun m ↦ (HomologicalComplex.singleObjHomologySelfIso
              (ComplexShape.up ℕ) 0 (G.obj.obj (op ⊤))).hom ≫ m) hmate.symm
    exact chunkL.trans chunkR.symm
  | succ n ih =>
    -- The cokernels of the chosen injective embeddings are again Leray on the two covers.
    have hQG : ∀ s : Finset ι, s.Nonempty → ∀ k,
        Subsingleton ((cokernel (Injective.ι G)).H' (k + 1) (s.inf U)) := by
      intro s hs k
      exact _root_.CategoryTheory.Sheaf.H'.subsingleton_X₃
        (TauCeti.injectiveCokernelSequence_shortExact G) _ (k + 1)
        (Abelian.Ext.subsingleton_of_injective _ _ _) (hG s hs (k + 1))
    have hQF : ∀ s : Finset ι, s.Nonempty → ∀ k,
        Subsingleton ((cokernel (Injective.ι F)).H' (k + 1)
          (s.inf fun i ↦ (Opens.map g).obj (U i))) := by
      intro s hs k
      exact _root_.CategoryTheory.Sheaf.H'.subsingleton_X₃
        (TauCeti.injectiveCokernelSequence_shortExact F) _ (k + 1)
        (Abelian.Ext.subsingleton_of_injective _ _ _) (hF s hs (k + 1))
    have hSG : (TauCeti.injectiveCokernelSequence G).ShortExact :=
      TauCeti.injectiveCokernelSequence_shortExact G
    have hSF : (TauCeti.injectiveCokernelSequence F).ShortExact :=
      TauCeti.injectiveCokernelSequence_shortExact F
    have hS_Gcech : (TauCeti.CategoryTheory.cechInjectiveCokernelSequence U G).ShortExact :=
      TauCeti.CategoryTheory.cechInjectiveCokernelSequence_shortExact U fun m a ↦
        CompleteLattice.finite_product_of_forall_finset_inf
          (p := fun W ↦ Subsingleton (G.H' 1 W)) U (fun s hs ↦ hG s hs 0) a
    have hS_Fcech : (TauCeti.CategoryTheory.cechInjectiveCokernelSequence
        (fun i ↦ (Opens.map g).obj (U i)) F).ShortExact :=
      TauCeti.CategoryTheory.cechInjectiveCokernelSequence_shortExact
        (fun i ↦ (Opens.map g).obj (U i)) fun m a ↦
          CompleteLattice.finite_product_of_forall_finset_inf
            (p := fun W ↦ Subsingleton (F.H' 1 W)) (fun i ↦ (Opens.map g).obj (U i))
            (fun s hs ↦ hF s hs 0) a
    -- The image of `G ⟶ g_* F` on the injective terms is the adjoint of `g^*` applied to a
    -- sheaf map, through the chosen injective embeddings and cokernels.
    let lam : ((Opens.map g).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj G ⟶ F :=
      (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv G F).symm χ
    have hSP : ((TauCeti.injectiveCokernelSequence G).map
        ((Opens.map g).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))).ShortExact :=
      hSG.map_of_exact _
    have hMono : Mono (((Opens.map g).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι G)) :=
      hSP.mono_f
    let phi2 : ((Opens.map g).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj
          (Injective.under G) ⟶ Injective.under F :=
      Injective.factorThru (lam ≫ Injective.ι F)
        (((Opens.map g).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι G))
    let chi' : Injective.under G ⟶ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj (Injective.under F) :=
      (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
        (Injective.under G) (Injective.under F)) phi2
    have hExt1 : Injective.ι G ≫ chi' = χ ≫
        ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι F) := by
      have e1 : (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
            G (Injective.under F))
            ((((Opens.map g).sheafPullback AddCommGrpCat.{u}
                (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι G)) ≫
              phi2) = Injective.ι G ≫ chi' :=
        CategoryTheory.Adjunction.homEquiv_naturality_left ((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)) (Injective.ι G) phi2
      have e2 : (((Opens.map g).sheafPullback AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι G)) ≫
            phi2 = lam ≫ Injective.ι F :=
        CategoryTheory.Injective.comp_factorThru _ _
      have e3 : (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
            G (Injective.under F)) (lam ≫ Injective.ι F) = χ ≫
          ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι F) := by
        rw [CategoryTheory.Adjunction.homEquiv_naturality_right ((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)), Equiv.apply_symm_apply]
      exact e1.symm.trans ((congrArg
        (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
          G (Injective.under F)) e2).trans e3)
    have hkX : Injective.ι G ≫
        (chi' ≫ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
          (cokernel.π (Injective.ι F))) = 0 := by
      calc Injective.ι G ≫
            (chi' ≫ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
              (cokernel.π (Injective.ι F)))
          = (Injective.ι G ≫ chi') ≫ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
              (cokernel.π (Injective.ι F)) := (Category.assoc _ _ _).symm
        _ = (χ ≫ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι F)) ≫
              ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
                (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
                (cokernel.π (Injective.ι F)) := by
            rw [hExt1]
        _ = χ ≫ (((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι F)) ≫
              ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
                (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
                (cokernel.π (Injective.ι F)) := Category.assoc _ _ _
        _ = χ ≫ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
              (Injective.ι F ≫ cokernel.π (Injective.ι F)) := by
            rw [← Functor.map_comp]
        _ = χ ≫ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
              (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map 0 := by
            rw [cokernel.condition]
        _ = 0 := by
            rw [Functor.map_zero]
            exact CategoryTheory.Limits.comp_zero
    have hEpiSG : Epi ((TauCeti.injectiveCokernelSequence G).g) := hSG.epi_g
    let rho := hSG.exact.desc (chi' ≫ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
        (cokernel.π (Injective.ι F))) hkX
    let phi3 : ((Opens.map g).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj
          (cokernel (Injective.ι G)) ⟶ cokernel (Injective.ι F) :=
      (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
        (cokernel (Injective.ι G)) (cokernel (Injective.ι F))).symm rho
    let phi : (TauCeti.injectiveCokernelSequence G).map
        ((Opens.map g).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)) ⟶
        TauCeti.injectiveCokernelSequence F :=
      { τ₁ := lam
        τ₂ := phi2
        τ₃ := phi3
        comm₁₂ := (CategoryTheory.Injective.comp_factorThru
          (lam ≫ Injective.ι F)
          (((Opens.map g).sheafPullback AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map (Injective.ι G))).symm
        comm₂₃ := by
          calc phi2 ≫ cokernel.π (Injective.ι F)
              = (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
                  (Injective.under G) (Injective.under F)).symm chi' ≫
                    cokernel.π (Injective.ι F) := by
                exact congrArg (· ≫ cokernel.π (Injective.ι F)) (Equiv.symm_apply_apply _ _).symm
            _ = (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
                  (Injective.under G) (cokernel (Injective.ι F))).symm
                    (chi' ≫ ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
                      (cokernel.π (Injective.ι F))) :=
                (CategoryTheory.Adjunction.homEquiv_naturality_right_symm ((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)) chi' (cokernel.π (Injective.ι F))).symm
            _ = (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).homEquiv
                  (Injective.under G) (cokernel (Injective.ι F))).symm
                    (cokernel.π (Injective.ι G) ≫ rho) := by
                rw [hSG.exact.g_desc _ hkX]
            _ = ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
                    (cokernel.π (Injective.ι G)) ≫ phi3 :=
                CategoryTheory.Adjunction.homEquiv_naturality_left_symm
                  ((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)) (cokernel.π (Injective.ι G)) rho }
    -- Naturality of the comparison `Č(g⁻¹U, F) ≅ Č(U, g₋*F)` in the presheaf, in the form of a
    -- commutation with the embedding into the injective sheaf and with the cokernel quotient.
    have compIsoF := TauCeti.CategoryTheory.cechComplexFunctor_map_comp_cechComplexCompIso_hom
      (Opens.map g) U F.obj (fun _ _ ↦ inferInstance) (Injective.ι F).hom
    have compIsoIF := TauCeti.CategoryTheory.cechComplexFunctor_map_comp_cechComplexCompIso_hom
      (Opens.map g) U (Injective.under F).obj
      (fun _ _ ↦ inferInstance) (cokernel.π (Injective.ι F)).hom
    have hExt1' : (Injective.ι G).hom ≫ chi'.hom = χ.hom ≫
        Functor.whiskerLeft (Opens.map g).op (Injective.ι F).hom := by
      have h := congrArg (fun m ↦ m.hom) hExt1
      simp only [ObjectProperty.FullSubcategory.comp_hom] at h
      exact h
    have hCoinv : (cokernel.π (Injective.ι G)).hom ≫ rho.hom = chi'.hom ≫
        Functor.whiskerLeft (Opens.map g).op (cokernel.π (Injective.ι F)).hom := by
      have h := congrArg (fun m ↦ m.hom) (hSG.exact.g_desc _ hkX)
      simp only [ObjectProperty.FullSubcategory.comp_hom] at h
      exact h
    let Phi : TauCeti.CategoryTheory.cechInjectiveCokernelSequence U G ⟶
        TauCeti.CategoryTheory.cechInjectiveCokernelSequence (fun i ↦ (Opens.map g).obj (U i)) F :=
      { τ₁ := (cechComplexFunctor U).map χ.hom ≫
          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
            fun _ _ ↦ inferInstance).inv
        τ₂ := (cechComplexFunctor U).map chi'.hom ≫
          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
            fun _ _ ↦ inferInstance).inv
        τ₃ := (cechComplexFunctor U).map rho.hom ≫
          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
            fun _ _ ↦ inferInstance).inv
        comm₁₂ := by
          symm
          calc (cechComplexFunctor U).map (Injective.ι G).hom ≫
                ((cechComplexFunctor U).map chi'.hom ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv)
              = ((cechComplexFunctor U).map (Injective.ι G).hom ≫ (cechComplexFunctor U).map chi'.hom) ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv := (Category.assoc _ _ _).symm
            _ = (cechComplexFunctor U).map ((Injective.ι G).hom ≫ chi'.hom) ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv := by
                rw [← Functor.map_comp]
            _ = (cechComplexFunctor U).map (χ.hom ≫
                  Functor.whiskerLeft (Opens.map g).op (Injective.ι F).hom) ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv := by
                exact congrArg (fun m ↦ (cechComplexFunctor U).map m ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv) hExt1'
            _ = (cechComplexFunctor U).map χ.hom ≫
                  (cechComplexFunctor U).map (Functor.whiskerLeft (Opens.map g).op (Injective.ι F).hom) ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv := by
                exact congrArg (· ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv)
                  (Functor.map_comp (cechComplexFunctor U) _ _)
            _ = (cechComplexFunctor U).map χ.hom ≫
                  ((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                    fun _ _ ↦ inferInstance).inv ≫
                  (cechComplexFunctor (fun i ↦ (Opens.map g).obj (U i))).map (Injective.ι F).hom) := by
                have e3 : (cechComplexFunctor U).map
                      (Functor.whiskerLeft (Opens.map g).op (Injective.ι F).hom) ≫
                      (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                        fun _ _ ↦ inferInstance).inv =
                    (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                      fun _ _ ↦ inferInstance).inv ≫
                    (cechComplexFunctor (fun i ↦ (Opens.map g).obj (U i))).map (Injective.ι F).hom := by
                  have h6 : (cechComplexFunctor U).map
                        (Functor.whiskerLeft (Opens.map g).op (Injective.ι F).hom) =
                      (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                        fun _ _ ↦ inferInstance).inv ≫
                        ((cechComplexFunctor (fun i ↦ (Opens.map g).obj (U i))).map (Injective.ι F).hom ≫
                          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                            fun _ _ ↦ inferInstance).hom) := by
                    rw [compIsoF, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
                  rw [h6, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
                exact (Category.assoc _ _ _).trans (congrArg ((cechComplexFunctor U).map χ.hom ≫ ·) e3)
            _ = ((cechComplexFunctor U).map χ.hom ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                    fun _ _ ↦ inferInstance).inv) ≫
                  (cechComplexFunctor (fun i ↦ (Opens.map g).obj (U i))).map (Injective.ι F).hom :=
                (Category.assoc _ _ _).symm
        comm₂₃ := by
          symm
          calc (cechComplexFunctor U).map (cokernel.π (Injective.ι G)).hom ≫
                ((cechComplexFunctor U).map rho.hom ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                    fun _ _ ↦ inferInstance).inv)
              = ((cechComplexFunctor U).map (cokernel.π (Injective.ι G)).hom ≫ (cechComplexFunctor U).map rho.hom) ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                    fun _ _ ↦ inferInstance).inv := (Category.assoc _ _ _).symm
            _ = (cechComplexFunctor U).map ((cokernel.π (Injective.ι G)).hom ≫ rho.hom) ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                    fun _ _ ↦ inferInstance).inv := by
                rw [← Functor.map_comp]
            _ = (cechComplexFunctor U).map (chi'.hom ≫
                  Functor.whiskerLeft (Opens.map g).op (cokernel.π (Injective.ι F)).hom) ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                    fun _ _ ↦ inferInstance).inv := by
                exact congrArg (fun m ↦ (cechComplexFunctor U).map m ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                    fun _ _ ↦ inferInstance).inv) hCoinv
            _ = (cechComplexFunctor U).map chi'.hom ≫
                  (cechComplexFunctor U).map (Functor.whiskerLeft (Opens.map g).op (cokernel.π (Injective.ι F)).hom) ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                    fun _ _ ↦ inferInstance).inv := by
                exact congrArg (· ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                    fun _ _ ↦ inferInstance).inv)
                  (Functor.map_comp (cechComplexFunctor U) _ _)
            _ = (cechComplexFunctor U).map chi'.hom ≫
                  ((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv ≫
                  (cechComplexFunctor (fun i ↦ (Opens.map g).obj (U i))).map (cokernel.π (Injective.ι F)).hom) := by
                have e3 : (cechComplexFunctor U).map
                      (Functor.whiskerLeft (Opens.map g).op (cokernel.π (Injective.ι F)).hom) ≫
                      (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                        fun _ _ ↦ inferInstance).inv =
                    (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                      fun _ _ ↦ inferInstance).inv ≫
                    (cechComplexFunctor (fun i ↦ (Opens.map g).obj (U i))).map (cokernel.π (Injective.ι F)).hom := by
                  have h6 : (cechComplexFunctor U).map
                        (Functor.whiskerLeft (Opens.map g).op (cokernel.π (Injective.ι F)).hom) =
                      (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                        fun _ _ ↦ inferInstance).inv ≫
                        ((cechComplexFunctor (fun i ↦ (Opens.map g).obj (U i))).map (cokernel.π (Injective.ι F)).hom ≫
                          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                            fun _ _ ↦ inferInstance).hom) := by
                    rw [compIsoIF, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
                  rw [h6, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
                exact (Category.assoc _ _ _).trans (congrArg ((cechComplexFunctor U).map chi'.hom ≫ ·) e3)
            _ = ((cechComplexFunctor U).map chi'.hom ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (Injective.under F).obj
                    fun _ _ ↦ inferInstance).inv) ≫
                  (cechComplexFunctor (fun i ↦ (Opens.map g).obj (U i))).map (cokernel.π (Injective.ι F)).hom :=
                (Category.assoc _ _ _).symm }
    -- The connecting maps of the Čech sequences commute with the comparison.
    have hepi : Epi (hS_Gcech.δ n (n + 1) rfl) :=
      hS_Gcech.epi_δ n (n + 1) rfl
        ((exactAt_cechComplexFunctor_obj_obj_of_injective U (Injective.under G) n).isZero_homology)
    have hsA := HomologicalComplex.HomologySequence.δ_naturality Phi hS_Gcech hS_Fcech n (n + 1) rfl
    rw [← cancel_epi (hS_Gcech.δ n (n + 1) rfl)]
    have hsB := TauCeti.Topology.δ_comp_homologyCechComplexIsoH_succ_hom
      (fun i ↦ (Opens.map g).obj (U i)) hU' F hF hQF hS_Fcech n
    have hsC := TauCeti.Topology.δ_comp_homologyCechComplexIsoH_succ_hom U hU G hG hQG hS_Gcech n
    have hsD := ih (cokernel (Injective.ι G)) (cokernel (Injective.ι F)) hQG hQF rho
    have hsL : hS_Gcech.δ n (n + 1) rfl ≫
          (HomologicalComplex.homologyMap
            ((cechComplexFunctor U).map χ.hom ≫
              (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                fun _ _ ↦ inferInstance).inv) (n + 1) ≫
            (TauCeti.Topology.homologyCechComplexIsoH
              (fun i ↦ (Opens.map g).obj (U i)) hU' F hF (n + 1)).hom) =
        (TauCeti.Topology.homologyCechComplexIsoH U hU (cokernel (Injective.ι G)) hQG n).hom ≫
          (AddCommGrpCat.ofHom
            ((CategoryTheory.Sheaf.H.map phi3 n).comp
              (CategoryTheory.Sheaf.H.pullback
                ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                  (AddCommGrpCat.of (ULift ℤ))).inv (cokernel (Injective.ι G)) n)) ≫
            AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSF n (n + 1) rfl)) := by
      calc hS_Gcech.δ n (n + 1) rfl ≫
              (HomologicalComplex.homologyMap
                ((cechComplexFunctor U).map χ.hom ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                    fun _ _ ↦ inferInstance).inv) (n + 1) ≫
                (TauCeti.Topology.homologyCechComplexIsoH
                  (fun i ↦ (Opens.map g).obj (U i)) hU' F hF (n + 1)).hom)
          = (hS_Gcech.δ n (n + 1) rfl ≫
              HomologicalComplex.homologyMap
                ((cechComplexFunctor U).map χ.hom ≫
                  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U F.obj
                    fun _ _ ↦ inferInstance).inv) (n + 1)) ≫
              (TauCeti.Topology.homologyCechComplexIsoH
                (fun i ↦ (Opens.map g).obj (U i)) hU' F hF (n + 1)).hom :=
            (Category.assoc _ _ _).symm
        _ = (HomologicalComplex.homologyMap
              ((cechComplexFunctor U).map rho.hom ≫
                (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                  fun _ _ ↦ inferInstance).inv) n ≫
              hS_Fcech.δ n (n + 1) rfl) ≫
              (TauCeti.Topology.homologyCechComplexIsoH
                (fun i ↦ (Opens.map g).obj (U i)) hU' F hF (n + 1)).hom :=
            congrArg (· ≫ (TauCeti.Topology.homologyCechComplexIsoH
              (fun i ↦ (Opens.map g).obj (U i)) hU' F hF (n + 1)).hom) hsA
        _ = HomologicalComplex.homologyMap
              ((cechComplexFunctor U).map rho.hom ≫
                (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                  fun _ _ ↦ inferInstance).inv) n ≫
              (hS_Fcech.δ n (n + 1) rfl ≫
                (TauCeti.Topology.homologyCechComplexIsoH
                  (fun i ↦ (Opens.map g).obj (U i)) hU' F hF (n + 1)).hom) :=
            Category.assoc _ _ _
        _ = HomologicalComplex.homologyMap
              ((cechComplexFunctor U).map rho.hom ≫
                (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                  fun _ _ ↦ inferInstance).inv) n ≫
              ((TauCeti.Topology.homologyCechComplexIsoH
                  (fun i ↦ (Opens.map g).obj (U i)) hU' (cokernel (Injective.ι F)) hQF n).hom ≫
                AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSF n (n + 1) rfl)) :=
            congrArg (HomologicalComplex.homologyMap
              ((cechComplexFunctor U).map rho.hom ≫
                (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                  fun _ _ ↦ inferInstance).inv) n ≫ ·) hsB
        _ = (HomologicalComplex.homologyMap
              ((cechComplexFunctor U).map rho.hom ≫
                (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map g) U (cokernel (Injective.ι F)).obj
                  fun _ _ ↦ inferInstance).inv) n ≫
              (TauCeti.Topology.homologyCechComplexIsoH
                (fun i ↦ (Opens.map g).obj (U i)) hU' (cokernel (Injective.ι F)) hQF n).hom) ≫
              AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSF n (n + 1) rfl) :=
            (Category.assoc _ _ _).symm
        _ = ((TauCeti.Topology.homologyCechComplexIsoH U hU (cokernel (Injective.ι G)) hQG n).hom ≫
              AddCommGrpCat.ofHom
                ((CategoryTheory.Sheaf.H.map phi3 n).comp
                  (CategoryTheory.Sheaf.H.pullback
                    ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                    ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                      (AddCommGrpCat.of (ULift ℤ))).inv (cokernel (Injective.ι G)) n))) ≫
              AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSF n (n + 1) rfl) :=
            congrArg (· ≫ AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSF n (n + 1) rfl)) hsD
        _ = (TauCeti.Topology.homologyCechComplexIsoH U hU (cokernel (Injective.ι G)) hQG n).hom ≫
              (AddCommGrpCat.ofHom
                ((CategoryTheory.Sheaf.H.map phi3 n).comp
                  (CategoryTheory.Sheaf.H.pullback
                    ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                    ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                      (AddCommGrpCat.of (ULift ℤ))).inv (cokernel (Injective.ι G)) n)) ≫
                AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSF n (n + 1) rfl)) :=
            Category.assoc _ _ _
    have hsR : hS_Gcech.δ n (n + 1) rfl ≫
          ((TauCeti.Topology.homologyCechComplexIsoH U hU G hG (n + 1)).hom ≫
            AddCommGrpCat.ofHom
              ((CategoryTheory.Sheaf.H.map lam (n + 1)).comp
                (CategoryTheory.Sheaf.H.pullback
                  ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                  ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                    (AddCommGrpCat.of (ULift ℤ))).inv G (n + 1)))) =
        (TauCeti.Topology.homologyCechComplexIsoH U hU (cokernel (Injective.ι G)) hQG n).hom ≫
          (AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSG n (n + 1) rfl) ≫
            AddCommGrpCat.ofHom
              ((CategoryTheory.Sheaf.H.map lam (n + 1)).comp
                (CategoryTheory.Sheaf.H.pullback
                  ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                  ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                    (AddCommGrpCat.of (ULift ℤ))).inv G (n + 1)))) := by
      calc hS_Gcech.δ n (n + 1) rfl ≫
              ((TauCeti.Topology.homologyCechComplexIsoH U hU G hG (n + 1)).hom ≫
                AddCommGrpCat.ofHom
                  ((CategoryTheory.Sheaf.H.map lam (n + 1)).comp
                    (CategoryTheory.Sheaf.H.pullback
                      ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                      ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                        (AddCommGrpCat.of (ULift ℤ))).inv G (n + 1))))
          = (hS_Gcech.δ n (n + 1) rfl ≫
              (TauCeti.Topology.homologyCechComplexIsoH U hU G hG (n + 1)).hom) ≫
              AddCommGrpCat.ofHom
                ((CategoryTheory.Sheaf.H.map lam (n + 1)).comp
                  (CategoryTheory.Sheaf.H.pullback
                    ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                    ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                      (AddCommGrpCat.of (ULift ℤ))).inv G (n + 1))) :=
            (Category.assoc _ _ _).symm
        _ = ((TauCeti.Topology.homologyCechComplexIsoH U hU (cokernel (Injective.ι G)) hQG n).hom ≫
              AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSG n (n + 1) rfl)) ≫
              AddCommGrpCat.ofHom
                ((CategoryTheory.Sheaf.H.map lam (n + 1)).comp
                  (CategoryTheory.Sheaf.H.pullback
                    ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                    ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                      (AddCommGrpCat.of (ULift ℤ))).inv G (n + 1))) :=
            congrArg (· ≫ AddCommGrpCat.ofHom
              ((CategoryTheory.Sheaf.H.map lam (n + 1)).comp
                (CategoryTheory.Sheaf.H.pullback
                  ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                  ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                    (AddCommGrpCat.of (ULift ℤ))).inv G (n + 1)))) hsC
        _ = (TauCeti.Topology.homologyCechComplexIsoH U hU (cokernel (Injective.ι G)) hQG n).hom ≫
              (AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSG n (n + 1) rfl) ≫
                AddCommGrpCat.ofHom
                  ((CategoryTheory.Sheaf.H.map lam (n + 1)).comp
                    (CategoryTheory.Sheaf.H.pullback
                      ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                      ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                        (AddCommGrpCat.of (ULift ℤ))).inv G (n + 1)))) :=
            Category.assoc _ _ _
    -- The two tails agree by compatibility of pullback with a morphism of short exact
    -- sequences.
    have hsE : AddCommGrpCat.ofHom
          ((CategoryTheory.Sheaf.H.map phi3 n).comp
            (CategoryTheory.Sheaf.H.pullback
              ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
              ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                (AddCommGrpCat.of (ULift ℤ))).inv (cokernel (Injective.ι G)) n)) ≫
          AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSF n (n + 1) rfl) =
        AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ hSG n (n + 1) rfl) ≫
          AddCommGrpCat.ofHom
            ((CategoryTheory.Sheaf.H.map lam (n + 1)).comp
              (CategoryTheory.Sheaf.H.pullback
                ((Opens.map g).sheafPullback AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
                ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
                  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
                  (AddCommGrpCat.of (ULift ℤ))).inv G (n + 1))) := by
      ext x
      simp only []
      exact (CategoryTheory.Sheaf.H.map_pullback_δ
        ((Opens.map g).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
        ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
          (AddCommGrpCat.of (ULift ℤ))).inv hSG hSF phi n (n + 1) rfl x).symm
    rw [hsL, hsR]
    exact congrArg
      ((TauCeti.Topology.homologyCechComplexIsoH U hU (cokernel (Injective.ι G)) hQG n).hom ≫ ·) hsE

end HodgeAtoms
