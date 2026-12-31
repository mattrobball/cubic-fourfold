module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatStalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.CategoryTheory.Sites.Over.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open Stacks (moduleStalkGerm ringStalkGerm commRingSheafToRingSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


/-- The frame only needs to be a basis on refinements seen by the point. -/
theorem stalk_free_of_supported_frame
    {D : Type (u + 1)} [SmallCategory.{u + 1} D]
    {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    (S : Sheaf Ktop CommRingCat.{u + 1}) (q : Ktop.Point)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf S))
    (r : ℕ) {I₀ : Type (u + 1)} [Fintype I₀] (e : I₀ ≃ Fin r)
    {Z Y₀ : D} (z : q.fiber.obj Z) (pZ : Z ⟶ Y₀)
    (σ : I₀ → (M'.over Y₀).sections)
    (hbij : ∀ (W : D) (f' : W ⟶ Y₀), Nonempty (q.fiber.obj W) →
      Function.Bijective (Fintype.linearCombination
        (↥(((ringCatSheaf S).over Y₀).obj.obj (op (Over.mk f'))))
        fun k ↦ (σ k).eval (op (Over.mk f')))) :
    Nonempty ((Stacks.sheafModuleFiberOfCommRing q S).obj M' ≅
      ModuleCat.of _ (ULift.{u + 1} (Fin r) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) := by
  classical
  -- The frame of `M'` over the slice objects of `Y₀`, named once and for all.
  have hA : ∀ {A B : D} (g : A ⟶ B) (f' : B ⟶ Y₀) (j : I₀),
      (M'.val.map g.op).hom ((σ j).eval (op (Over.mk f')))
        = (σ j).eval (op (Over.mk (g ≫ f'))) := by
    intro A B g f' j
    have hu := PresheafOfModules.sections_property (σ j)
      (op (Over.homMk g (U := Over.mk (g ≫ f')) (V := Over.mk f') rfl))
    exact hu
  -- The frame germs in the stalk at `q`.
  set t : I₀ → M'.val.obj (op Z) := fun j ↦ (σ j).eval (op (Over.mk pZ))
  set β : I₀ → ↥(Stacks.moduleStalk q S M') :=
    fun j ↦ Stacks.moduleStalkGerm q S M' Z z (t j)
  /- Step 2: the frame germs span the stalk. -/
  have hspan : ⊤ ≤ Submodule.span ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)
      (Set.range β) := by
    rintro m -
    obtain ⟨U, x, s, rfl⟩ := Stacks.moduleStalkGerm_jointly_surjective q S M' m
    obtain ⟨W, w, g, p, hg, hp⟩ :=
      Stacks.exists_common_neighborhood₂ q
        (fun _ : PUnit.{1} ↦ U) (fun _ : PUnit.{1} ↦ Z) (fun _ ↦ x) (fun _ ↦ z)
    have hgU : q.fiber.map (g PUnit.unit) w = x := hg PUnit.unit
    have hpZ : q.fiber.map (p PUnit.unit) w = z := hp PUnit.unit
    have hm : Stacks.moduleStalkGerm q S M' W w
          ((M'.val.map (g PUnit.unit).op).hom s)
        = Stacks.moduleStalkGerm q S M' U x s := by
      rw [Stacks.moduleStalkGerm_restrict q S M' (g PUnit.unit) w s, hgU]
    rw [← hm]
    set fW : W ⟶ Y₀ := (p PUnit.unit) ≫ pZ
    obtain ⟨c, hc⟩ := (hbij W fW ⟨w⟩).2 ((M'.val.map (g PUnit.unit).op).hom s)
    rw [Fintype.linearCombination_apply] at hc
    have hmap : Stacks.moduleStalkGerm q S M' W w
        (∑ i, c i • (σ i).eval (op (Over.mk fW)))
        = ∑ i, Stacks.moduleStalkGerm q S M' W w
          (c i • (σ i).eval (op (Over.mk fW))) :=
      _root_.map_sum _ _ _
    have key : Stacks.moduleStalkGerm q S M' W w
        ((M'.val.map (g PUnit.unit).op).hom s)
        = ∑ i, Stacks.moduleStalkGerm q S M' W w
          (c i • (σ i).eval (op (Over.mk fW))) :=
      (congrArg (Stacks.moduleStalkGerm q S M' W w) hc.symm).trans hmap
    refine key ▸ Submodule.sum_mem _ fun j _ ↦ ?_
    have ht : Stacks.moduleStalkGerm q S M' W w ((σ j).eval (op (Over.mk fW))) = β j := by
      have hr := Stacks.moduleStalkGerm_restrict q S M'
        (p PUnit.unit) w ((σ j).eval (op (Over.mk pZ)))
      rw [hpZ, hA (p PUnit.unit) pZ j, show (p PUnit.unit) ≫ pZ = fW from rfl] at hr
      exact hr
    have hsm : Stacks.moduleStalkGerm q S M' W w (c j • (σ j).eval (op (Over.mk fW)))
        = ringStalkGerm q S W w (c j) • β j := by
      show Stacks.moduleStalkGerm q S M' W w
          ((c j : ↥((commRingSheafToRingSheaf S).obj.obj (op W))) •
            ((σ j).eval (op (Over.mk fW)) : M'.val.obj (op W))) = _
      calc Stacks.moduleStalkGerm q S M' W w
            ((c j : ↥((commRingSheafToRingSheaf S).obj.obj (op W))) •
              ((σ j).eval (op (Over.mk fW)) : M'.val.obj (op W)))
          = ringStalkGerm q S W w (c j) •
              Stacks.moduleStalkGerm q S M' W w ((σ j).eval (op (Over.mk fW))) :=
            Stacks.moduleStalkGerm_smul q S M' W w _ _
        _ = ringStalkGerm q S W w (c j) • β j :=
            congrArg (fun x ↦ ringStalkGerm q S W w (c j) • x) ht
    refine hsm ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  /- Step 3: the frame germs are linearly independent in the stalk. -/
  have hli : LinearIndependent
      ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj) β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose U₁ ξ₁ a₁ ha₁ using fun j ↦
      Stacks.ringStalkGerm_jointly_surjective q S (c j)
    obtain ⟨W, w, g, p, hg, hp⟩ :=
      Stacks.exists_common_neighborhood₂ q
        (fun _ : PUnit.{1} ↦ Z) U₁ (fun _ ↦ z) ξ₁
    have hgZ : q.fiber.map (g PUnit.unit) w = z := hg PUnit.unit
    have hp₁ : ∀ j, q.fiber.map (p j) w = ξ₁ j := hp
    set f' : W ⟶ Y₀ := (g PUnit.unit) ≫ pZ
    set a : I₀ → ↥(((ringCatSheaf S).over Y₀).obj.obj (op (Over.mk f'))) :=
      fun j ↦ ((ringCatSheaf S).obj.map (p j).op (a₁ j) :
        ↥(((ringCatSheaf S).over Y₀).obj.obj (op (Over.mk f'))))
    have ha : ∀ j, ringStalkGerm q S W w (a j) = c j := fun j ↦
      (Stacks.ringStalkGerm_restrict q S (p j) w (a₁ j)).trans
        (by rw [hp₁ j]; exact ha₁ j)
    have hcW : Stacks.moduleStalkGerm q S M' W w
        (∑ j, a j • (σ j).eval (op (Over.mk f'))) = 0 := by
      have hmapg : Stacks.moduleStalkGerm q S M' W w
          (∑ j, a j • (σ j).eval (op (Over.mk f')))
          = ∑ j, Stacks.moduleStalkGerm q S M' W w (a j • (σ j).eval (op (Over.mk f'))) :=
        _root_.map_sum _ _ _
      have hterm : ∀ j, Stacks.moduleStalkGerm q S M' W w (a j • (σ j).eval (op (Over.mk f')))
          = c j • β j := fun j ↦ by
        have hr := Stacks.moduleStalkGerm_restrict q S M'
          (g PUnit.unit) w ((σ j).eval (op (Over.mk pZ)))
        rw [hA (g PUnit.unit) pZ j, hgZ, show (g PUnit.unit) ≫ pZ = f' from rfl] at hr
        calc Stacks.moduleStalkGerm q S M' W w (a j • (σ j).eval (op (Over.mk f')))
            = ringStalkGerm q S W w (a j) •
                Stacks.moduleStalkGerm q S M' W w ((σ j).eval (op (Over.mk f'))) :=
              Stacks.moduleStalkGerm_smul q S M' W w _ _
          _ = ringStalkGerm q S W w (a j) • β j :=
              congrArg (fun x ↦ ringStalkGerm q S W w (a j) • x) hr
          _ = c j • β j := congrArg (fun x ↦ x • β j) (ha j)
      exact hmapg.trans
        ((Finset.sum_congr rfl fun j _ ↦ hterm j).trans hc)
    obtain ⟨W'', g'', w', hg'', res⟩ :=
      Stacks.exists_restrict_eq_zero_of_moduleStalkGerm_eq_zero q S M' W w _ hcW
    set f'' : W'' ⟶ Y₀ := g'' ≫ f'
    set a'' : I₀ → ↥(((ringCatSheaf S).over Y₀).obj.obj (op (Over.mk f''))) :=
      fun j ↦ ((ringCatSheaf S).over Y₀).obj.map
        (Opposite.op (Over.homMk g'' (U := Over.mk f'') (V := Over.mk f') rfl)) (a j)
    have hterm2 : ∀ j, ((M'.over Y₀).val.map
          (Opposite.op (Over.homMk g'' (U := Over.mk f'') (V := Over.mk f') rfl))).hom
        (a j • (σ j).eval (op (Over.mk f')))
        = a'' j • (σ j).eval (op (Over.mk f'')) := fun j ↦ by
      have h2 := PresheafOfModules.map_smul ((M'.over Y₀).val)
        (Opposite.op (Over.homMk g'' (U := Over.mk f'') (V := Over.mk f') rfl))
        (a j) ((σ j).eval (op (Over.mk f')))
      have hA' : ((M'.over Y₀).val.map
            (Opposite.op (Over.homMk g'' (U := Over.mk f'') (V := Over.mk f') rfl))).hom
          ((σ j).eval (op (Over.mk f')))
          = (σ j).eval (op (Over.mk f'')) := by
        have hu := PresheafOfModules.sections_property (σ j)
          (Opposite.op (Over.homMk g'' (U := Over.mk f'') (V := Over.mk f') rfl))
        exact hu
      rw [hA'] at h2
      exact h2
    have hmapg : ((M'.over Y₀).val.map
          (Opposite.op (Over.homMk g'' (U := Over.mk f'') (V := Over.mk f') rfl))).hom
        (∑ j, a j • (σ j).eval (op (Over.mk f'))) =
        ∑ j, ((M'.over Y₀).val.map
          (Opposite.op (Over.homMk g'' (U := Over.mk f'') (V := Over.mk f') rfl))).hom
          (a j • (σ j).eval (op (Over.mk f'))) :=
      _root_.map_sum _ _ _
    have hsum : (∑ j, a'' j • (σ j).eval (op (Over.mk f''))) = 0 := by
      have step1 : (∑ j, a'' j • (σ j).eval (op (Over.mk f'')))
          = ∑ j, ((M'.over Y₀).val.map
              (Opposite.op (Over.homMk g'' (U := Over.mk f'') (V := Over.mk f') rfl))).hom
            (a j • (σ j).eval (op (Over.mk f'))) :=
        Finset.sum_congr rfl fun j _ ↦ (hterm2 j).symm
      rw [step1, ← hmapg]
      exact res
    have hbij'' := (hbij W'' f'' ⟨w'⟩).1
    have h0 : Fintype.linearCombination
        (↥(((ringCatSheaf S).over Y₀).obj.obj (op (Over.mk f''))))
        (fun k ↦ (σ k).eval (op (Over.mk f''))) a'' = 0 := hsum
    have ha'' : a'' = 0 := hbij'' (h0.trans (map_zero _).symm)
    intro j
    have hj : a'' j = 0 := by
      have hj0 := congrFun ha'' j
      simpa only [Pi.zero_apply] using hj0
    have hr1 : ringStalkGerm q S W'' w'
        (a'' j : ↥((commRingSheafToRingSheaf S).obj.obj (op W''))) = 0 := by
      rw [hj]
      exact map_zero _
    have hr3 : (a'' j : ↥((commRingSheafToRingSheaf S).obj.obj (op W'')))
        = ((ringCatSheaf S).obj.map g''.op).hom
            (a j : ↥((ringCatSheaf S).obj.obj (op W))) := rfl
    rw [hr3, Stacks.ringStalkGerm_restrict q S g'' w' _] at hr1
    rw [hg'', ha j] at hr1
    exact hr1
  /- Step 4: the frame germs give the isomorphism with the standard module on `ULift (Fin r)`. -/
  let : Module ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)
      ↥(Stacks.moduleStalk q S M') := (Stacks.moduleStalk q S M').isModule
  let : Module ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)
      ↥((Stacks.sheafModuleFiber q (commRingSheafToRingSheaf S)).obj M') :=
    (Stacks.moduleStalk q S M').isModule
  let basisI : Module.Basis I₀
      ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)
      ↥(Stacks.moduleStalk q S M') := Module.Basis.mk hli hspan
  let basisU : Module.Basis (ULift.{u + 1} (Fin r))
      ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)
      ↥(Stacks.moduleStalk q S M') :=
    basisI.reindex (e.trans Equiv.ulift.symm)
  let eLin : Stacks.moduleStalk q S M' ≃ₗ[↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj
        S.obj)]
      (ULift.{u + 1} (Fin r) → ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) :=
    basisU.equivFun
  exact ⟨{ hom := ModuleCat.ofHom eLin.toLinearMap
           inv := ModuleCat.ofHom eLin.symm.toLinearMap
           hom_inv_id := ModuleCat.hom_ext (by
             show eLin.symm.toLinearMap ∘ₗ eLin.toLinearMap = LinearMap.id
             refine LinearMap.ext fun x ↦ ?_
             exact eLin.symm_apply_apply x)
           inv_hom_id := ModuleCat.hom_ext (by
             show eLin.toLinearMap ∘ₗ eLin.symm.toLinearMap = LinearMap.id
             refine LinearMap.ext fun x ↦ ?_
             exact eLin.apply_symm_apply x) }⟩
universe u

/-- If a module on the small etale site of a stack has constant rank `r`, then its pullback along any
morphism of ringed topoi has free stalks of rank `r`. -/
theorem stalk_modulePullback_free_of_etaleModuleHasRank
    {X : StackInGroupoids.{u}} {D : Type (u + 1)} [SmallCategory.{u + 1} D]
    {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify Ktop AddCommGrpCat.{u + 1}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (S : Sheaf Ktop CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) S)
    (q : Ktop.Point)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (r : ℕ)
    (hN : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj N) r) :
    Nonempty ((Stacks.sheafModuleFiberOfCommRing q S).obj
        ((Sheaf.modulePullback _ S φ).obj N) ≅
      ModuleCat.of _ (ULift.{u + 1} (Fin r) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) := by
  set M' := (Sheaf.modulePullback _ S φ).obj N with hM'
  obtain ⟨q₀, hq₀, hr₀⟩ := hN.exists_frames
  obtain ⟨q₁, hq₁, hr₁⟩ :=
    rankData_of_restrictScalars_cancel (structureSheafComparison X) N r q₀ hq₀ hr₀
  obtain ⟨f, -, -, hfin, hTrans⟩ :=
    StacksBridge.ringedToposModulePullback_finiteLocallyFreeData_of_isFiniteLocallyFreeOnSite
      (structureSheafCommRing X.toSchPseudofunctor) S φ N q₁ hq₁ r hr₁
  obtain ⟨q₂, hq₂, hr₂⟩ := hTrans
    (Stacks.AlgebraicGeometry.RingedToposHom.isFiniteLocallyFreeOnSite_pullbackModules f _ hfin)
  have := hq₂
  classical
  have hre : ∀ i, (q₂.generators i).I ≃ Fin r := fun i ↦ Classical.choice (hr₂ i)
  /- Step 1: pick a neighbourhood `(Z, z)` of `q` over some member of the cover. -/
  have hE : Nonempty q.fiber.Elements := IsCofiltered.nonempty
  obtain ⟨E⟩ := hE
  obtain ⟨Z, h, hf, z, hz⟩ :=
    q.jointly_surjective (Sieve.ofObjects q₂.X E.1) (q₂.coversTop E.1) E.2
  obtain ⟨i₀, ⟨pZ⟩⟩ := (Sieve.mem_ofObjects_iff q₂.X h).1 hf
  set Y₀ := q₂.X i₀
  set I₀ := (q₂.generators i₀).I
  have : Fintype I₀ := Fintype.ofEquiv _ (hre i₀).symm
  set σ := (q₂.generators i₀).s
  have : IsIso ((M'.over Y₀).freeHomEquiv.symm σ) := hq₂.isIso i₀
  -- The bijectivity of the frame linear-combination map over every object of the slice.
  have hbij : ∀ (W : D) (f' : W ⟶ Y₀),
      Function.Bijective (Fintype.linearCombination
        (↥(((ringCatSheaf S).over Y₀).obj.obj (op (Over.mk f'))))
        fun k ↦ (σ k).eval (op (Over.mk f'))) :=
    fun W f' ↦ TauCeti.SheafOfModules.bijective_linearCombination_of_isIso
      (R := S.over Y₀) (hs := hq₂.isIso i₀) σ (op (Over.mk f'))
  exact stalk_free_of_supported_frame S q M' r (hre i₀) z pZ σ (fun W f _ => hbij W f)

end HodgeAtoms.Stack
