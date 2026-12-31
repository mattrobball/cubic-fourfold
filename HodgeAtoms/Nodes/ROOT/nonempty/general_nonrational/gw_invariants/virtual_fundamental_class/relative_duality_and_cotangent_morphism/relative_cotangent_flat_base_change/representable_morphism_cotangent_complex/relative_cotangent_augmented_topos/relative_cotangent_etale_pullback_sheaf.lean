module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf_public.simplicialSpaceEtaleSite_degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

attribute [local instance] CategoryTheory.uliftCategory


/-- A presheaf of types on the total small étale site of a diagram of algebraic spaces is a
sheaf for the total small étale topology whenever its restriction to each level along the
canonical degree inclusion is a sheaf for that level's small étale topology. -/
theorem simplicialSpaceEtaleSite_isSheaf_of_degreewise {C : Type v} [Category.{w} C]
    (D : Cᵒᵖ ⥤ AlgSpace.{u})
    (P : (SimplicialSpaceEtaleSite D)ᵒᵖ ⥤ Type t)
    (hι_isSheaf : ∀ (m : Cᵒᵖ),
      Presieve.IsSheaf (etaleTopology (ofAlgSpace (D.obj m)).toSchPseudofunctor)
        ((simplicialSpaceEtaleSite_degreeInclusion D m).op ⋙ P)) :
    Presheaf.IsSheaf (SimplicialSpaceEtaleSite.topology D) P := by
  let ι := simplicialSpaceEtaleSite_degreeInclusion D
  let toEtale (U : SimplicialSpaceEtaleSite D) :
      AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj U.obj.right)).toSchPseudofunctor :=
    ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom, (isEtaleSpaceHom_iff _).1 U.property⟩
  have htoEtale_hom (U : SimplicialSpaceEtaleSite D) :
      ((ι U.obj.right).obj (toEtale U)).obj.hom = U.obj.hom := by
    apply InducedCategory.hom_ext
    ext T x
    rfl
  let toEtaleIso (U : SimplicialSpaceEtaleSite D) :
      (ι U.obj.right).obj (toEtale U) ≅ U :=
    { hom := ObjectProperty.homMk
        { left := 𝟙 U.obj.left
          right := 𝟙 U.obj.right
          w := by
            change 𝟙 U.obj.left ≫ U.obj.hom = ((ι U.obj.right).obj (toEtale U)).obj.hom ≫ D.map (𝟙 U.obj.right)
            erw [htoEtale_hom U, D.map_id, Category.id_comp] }
      inv := ObjectProperty.homMk
        { left := 𝟙 U.obj.left
          right := 𝟙 U.obj.right
          w := by
            change 𝟙 U.obj.left ≫ ((ι U.obj.right).obj (toEtale U)).obj.hom = U.obj.hom ≫ D.map (𝟙 U.obj.right)
            erw [htoEtale_hom U, D.map_id, Category.id_comp] }
      hom_inv_id := by
        apply InducedCategory.hom_ext
        apply CommaMorphism.ext
        · exact Category.id_comp _
        · exact Category.id_comp _
      inv_hom_id := by
        apply InducedCategory.hom_ext
        apply CommaMorphism.ext
        · exact Category.id_comp _
        · exact Category.id_comp _ }
  have hPullbackCover :
      ∀ {U W : SimplicialSpaceEtaleSite D} (g : W ⟶ U) (R : Presieve U),
        R ∈ (SimplicialSpaceEtaleSite.precoverage D) U →
        ∃ (I : Type (max (u + 1) v w))
          (A_i : I → AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj W.obj.right)).toSchPseudofunctor)
          (π_et : ∀ i, A_i i ⟶ toEtale W),
          (Presieve.ofArrows A_i π_et ∈
            etalePrecoverage (ofAlgSpace (D.obj W.obj.right)).toSchPseudofunctor (toEtale W)) ∧
          (Presieve.ofArrows (fun i => (ι W.obj.right).obj (A_i i))
            (fun i => (ι W.obj.right).map (π_et i) ≫ (toEtaleIso W).hom) ∈
            (SimplicialSpaceEtaleSite.precoverage D) W) ∧
          (∀ i, ((Sieve.generate R).pullback g).arrows
            ((ι W.obj.right).map (π_et i) ≫ (toEtaleIso W).hom)) := by
    intro U W g R hR
    rw [SimplicialSpaceEtaleSite.precoverage_mem_iff] at hR
    let I : Type (max (u + 1) v w) := Σ Y : SimplicialSpaceEtaleSite D, { r : Y ⟶ U // R r }
    choose S_i p₁ p₂ hp_comm hp₁_et hp_surj using fun i : I =>
      exists_scheme_refinement_of_etale g.hom.left i.2.1.hom.left (hR.1 i.2.1 i.2.2).2
    let P_i (i : I) : AlgSpace.{u} := AlgSpace.ofScheme.obj (S_i i)
    let A_i (i : I) : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj W.obj.right)).toSchPseudofunctor :=
      ⟨P_i i, HodgeAtoms.Stack.ofPresheafHom (p₁ i ≫ W.obj.hom).hom,
        (isEtaleSpaceHom_iff _).1 (isEtaleSpaceHom_comp (p₁ i) W.obj.hom (hp₁_et i) W.property)⟩
    let π_et (i : I) : A_i i ⟶ toEtale W :=
      (((algebraicSpace_etaleSite_comparison (D.obj W.obj.right)).2
        (A_i i) (toEtale W) (p₁ i ≫ W.obj.hom) W.obj.hom rfl rfl).2 (p₁ i) rfl).choose
    have hπ_et_φ (i : I) : EtaleSiteHom.φ (π_et i) = p₁ i :=
      (((algebraicSpace_etaleSite_comparison (D.obj W.obj.right)).2
        (A_i i) (toEtale W) (p₁ i ≫ W.obj.hom) W.obj.hom rfl rfl).2 (p₁ i) rfl).choose_spec.1
    have hAi_hom (i : I) : ((ι W.obj.right).obj (A_i i)).obj.hom = p₁ i ≫ W.obj.hom := by
      apply InducedCategory.hom_ext
      ext T x
      rfl
    have hsurj : ∀ x : Points W.obj.left.obj,
        ∃ i : I, ∃ y : Points (P_i i).obj, Points.map (p₁ i).hom y = x := by
      intro x
      obtain ⟨Y, r, hr, y, hy⟩ := hR.2 (Points.map g.hom.left.hom x)
      obtain ⟨z, hz⟩ := hp_surj ⟨Y, r, hr⟩ x y hy.symm
      exact ⟨⟨Y, r, hr⟩, z, hz⟩
    refine ⟨I, A_i, π_et, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro Z h hh
        cases hh with | mk i =>
        rw [hπ_et_φ i]
        exact hp₁_et i
      · intro x
        obtain ⟨i, y, hy⟩ := hsurj x
        refine ⟨A_i i, π_et i, Presieve.ofArrows.mk i, y, ?_⟩
        rw [hπ_et_φ i]
        exact hy
    · rw [SimplicialSpaceEtaleSite.precoverage_mem_iff]
      refine ⟨?_, ?_⟩
      · intro Z h hh
        cases hh with | mk i =>
        refine ⟨?_, ?_⟩
        · change IsIso (𝟙 W.obj.right ≫ 𝟙 W.obj.right)
          rw [Category.id_comp]
          infer_instance
        · change IsEtaleSpaceHom (EtaleSiteHom.φ (π_et i) ≫ 𝟙 W.obj.left)
          rw [Category.comp_id, hπ_et_φ i]
          exact hp₁_et i
      · intro x
        obtain ⟨i, y, hy⟩ := hsurj x
        refine ⟨(ι W.obj.right).obj (A_i i), (ι W.obj.right).map (π_et i) ≫ (toEtaleIso W).hom,
          Presieve.ofArrows.mk i, y, ?_⟩
        change Points.map (EtaleSiteHom.φ (π_et i) ≫ 𝟙 W.obj.left).hom y = x
        rw [Category.comp_id, hπ_et_φ i]
        exact hy
    · intro i
      have : IsIso i.2.1.hom.right := (hR.1 i.2.1 i.2.2).1
      let rh : W.obj.right ⟶ i.1.obj.right := g.hom.right ≫ inv i.2.1.hom.right
      have hqw : p₂ i ≫ i.1.obj.hom = ((ι W.obj.right).obj (A_i i)).obj.hom ≫ D.map rh := by
        erw [hAi_hom i]
        apply (cancel_mono (D.map i.2.1.hom.right)).mp
        have hrh : rh ≫ i.2.1.hom.right = g.hom.right := by simp [rh]
        have hrw : i.1.obj.hom ≫ D.map i.2.1.hom.right = i.2.1.hom.left ≫ U.obj.hom :=
          i.2.1.hom.w.symm
        have hgw : W.obj.hom ≫ D.map g.hom.right = g.hom.left ≫ U.obj.hom :=
          g.hom.w.symm
        calc (p₂ i ≫ i.1.obj.hom) ≫ D.map i.2.1.hom.right
            = p₂ i ≫ (i.1.obj.hom ≫ D.map i.2.1.hom.right) := Category.assoc _ _ _
          _ = p₂ i ≫ (i.2.1.hom.left ≫ U.obj.hom) := congrArg (p₂ i ≫ ·) hrw
          _ = (p₂ i ≫ i.2.1.hom.left) ≫ U.obj.hom := (Category.assoc _ _ _).symm
          _ = (p₁ i ≫ g.hom.left) ≫ U.obj.hom := congrArg (· ≫ U.obj.hom) (hp_comm i).symm
          _ = p₁ i ≫ (g.hom.left ≫ U.obj.hom) := Category.assoc _ _ _
          _ = p₁ i ≫ (W.obj.hom ≫ D.map g.hom.right) := congrArg (p₁ i ≫ ·) hgw.symm
          _ = (p₁ i ≫ W.obj.hom) ≫ D.map (rh ≫ i.2.1.hom.right) := by rw [← Category.assoc, hrh]
          _ = ((p₁ i ≫ W.obj.hom) ≫ D.map rh) ≫ D.map i.2.1.hom.right := by rw [D.map_comp, ← Category.assoc]
      let q_i : (ι W.obj.right).obj (A_i i) ⟶ i.1 :=
        ObjectProperty.homMk
          { left := p₂ i
            right := rh
            w := hqw }
      refine ⟨i.1, q_i, i.2.1, i.2.2, ?_⟩
      apply InducedCategory.hom_ext
      apply CommaMorphism.ext
      · change p₂ i ≫ i.2.1.hom.left = (EtaleSiteHom.φ (π_et i) ≫ 𝟙 W.obj.left) ≫ g.hom.left
        rw [Category.comp_id, hπ_et_φ i]
        exact (hp_comm i).symm
      · change rh ≫ i.2.1.hom.right = (𝟙 W.obj.right ≫ 𝟙 W.obj.right) ≫ g.hom.right
        simp [rh]
  have hP_comp : ∀ {A B C : SimplicialSpaceEtaleSite D} (u : A ⟶ B) (v : B ⟶ C) (s : P.obj (op C)),
      P.map u.op (P.map v.op s) = P.map (u ≫ v).op s := by
    intro A B C u v s
    have h := ConcreteCategory.congr_hom (CC := fun X => X) (P.map_comp v.op u.op) s
    exact h.symm
  have hP_id : ∀ {A : SimplicialSpaceEtaleSite D} (s : P.obj (op A)),
      P.map (𝟙 A).op s = s := by
    intro A s
    exact ConcreteCategory.congr_hom (CC := fun X => X) (P.map_id (op A)) s
  have hSep :
      ∀ {U W : SimplicialSpaceEtaleSite D} (g : W ⟶ U) (R : Presieve U),
        R ∈ (SimplicialSpaceEtaleSite.precoverage D) U →
        Presieve.IsSeparatedFor P ((Sieve.generate R).pullback g).arrows := by
    intro U W g R hR x s₁ s₂ hs₁ hs₂
    obtain ⟨I, A_i, π_et, hRet, -, hmem⟩ := hPullbackCover g R hR
    let m := W.obj.right
    let S_et : Sieve (toEtale W) := Sieve.generate (Presieve.ofArrows A_i π_et)
    have hS_et : S_et ∈ etaleTopology (ofAlgSpace (D.obj m)).toSchPseudofunctor (toEtale W) :=
      Precoverage.generate_mem_toGrothendieck hRet
    have hmem_et : ∀ ⦃Z : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor⦄
        (u : Z ⟶ toEtale W), S_et.arrows u →
        ((Sieve.generate R).pullback g).arrows ((ι m).map u ≫ (toEtaleIso W).hom) := by
      intro Z u ⟨B, k, r, hr, hkr⟩
      cases hr with | mk i =>
      rw [← hkr, Functor.map_comp, Category.assoc]
      exact ((Sieve.generate R).pullback g).downward_closed (hmem i) ((ι m).map k)
    let x_et : Presieve.FamilyOfElements ((ι m).op ⋙ P) S_et.arrows :=
      fun Z u hu => x ((ι m).map u ≫ (toEtaleIso W).hom) (hmem_et u hu)
    have hs₁_et : x_et.IsAmalgamation (P.map (toEtaleIso W).hom.op s₁) := by
      intro Z u hu
      change P.map ((ι m).map u).op (P.map (toEtaleIso W).hom.op s₁) = _
      rw [hP_comp]
      exact hs₁ _ (hmem_et u hu)
    have hs₂_et : x_et.IsAmalgamation (P.map (toEtaleIso W).hom.op s₂) := by
      intro Z u hu
      change P.map ((ι m).map u).op (P.map (toEtaleIso W).hom.op s₂) = _
      rw [hP_comp]
      exact hs₂ _ (hmem_et u hu)
    have heq := ((hι_isSheaf m) S_et hS_et).isSeparatedFor x_et _ _ hs₁_et hs₂_et
    have h1 := congrArg (P.map (toEtaleIso W).inv.op) heq
    rw [hP_comp, hP_comp, (toEtaleIso W).inv_hom_id, hP_id, hP_id] at h1
    exact h1
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type, SimplicialSpaceEtaleSite.topology_eq]
  rw [Precoverage.isSheaf_toGrothendieck_iff]
  intro U W g R hR
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨hSep g R hR, ?_⟩
  intro x hx
  obtain ⟨I, A_i, π_et, hRet, hR', hmem⟩ := hPullbackCover g R hR
  let m := W.obj.right
  let S_et : Sieve (toEtale W) := Sieve.generate (Presieve.ofArrows A_i π_et)
  have hS_et : S_et ∈ etaleTopology (ofAlgSpace (D.obj m)).toSchPseudofunctor (toEtale W) :=
    Precoverage.generate_mem_toGrothendieck hRet
  have hmem_et : ∀ ⦃Z : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor⦄
      (u : Z ⟶ toEtale W), S_et.arrows u →
      ((Sieve.generate R).pullback g).arrows ((ι m).map u ≫ (toEtaleIso W).hom) := by
    intro Z u ⟨B, k, r, hr, hkr⟩
    cases hr with | mk i =>
    rw [← hkr, Functor.map_comp, Category.assoc]
    exact ((Sieve.generate R).pullback g).downward_closed (hmem i) ((ι m).map k)
  let x_et : Presieve.FamilyOfElements ((ι m).op ⋙ P) S_et.arrows :=
    fun Z u hu => x ((ι m).map u ≫ (toEtaleIso W).hom) (hmem_et u hu)
  have hx_et : x_et.Compatible := by
    intro Z₁ Z₂ Z g₁ g₂ u₁ u₂ hu₁ hu₂ hcomm
    have hcomm' : (ι m).map g₁ ≫ ((ι m).map u₁ ≫ (toEtaleIso W).hom) =
        (ι m).map g₂ ≫ ((ι m).map u₂ ≫ (toEtaleIso W).hom) := by
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hcomm]
    exact hx _ _ (hmem_et u₁ hu₁) (hmem_et u₂ hu₂) hcomm'
  obtain ⟨t_et, ht_et, -⟩ := (hι_isSheaf m) S_et hS_et x_et hx_et
  let t : P.obj (op W) := P.map (toEtaleIso W).inv.op t_et
  refine ⟨t, fun Z u hu => ?_⟩
  let R' : Presieve W := Presieve.ofArrows (fun i => (ι m).obj (A_i i))
    (fun i => (ι m).map (π_et i) ≫ (toEtaleIso W).hom)
  let xZ : Presieve.FamilyOfElements P ((Sieve.generate R').pullback u).arrows :=
    fun Z' v _ => P.map v.op (x u hu)
  refine hSep u R' hR' xZ (P.map u.op t) (x u hu) ?_ (fun _ _ _ => rfl)
  intro Z' v ⟨Y, w, π, hπ, hwπ⟩
  cases hπ with | mk i =>
  have ht_π : P.map ((ι m).map (π_et i) ≫ (toEtaleIso W).hom).op t =
      x ((ι m).map (π_et i) ≫ (toEtaleIso W).hom) (hmem i) := by
    have h1 := ht_et (π_et i) ⟨A_i i, 𝟙 (A_i i), π_et i, Presieve.ofArrows.mk i, Category.id_comp _⟩
    change P.map ((ι m).map (π_et i)).op t_et =
      x ((ι m).map (π_et i) ≫ (toEtaleIso W).hom) _ at h1
    rw [← h1]
    change P.map ((ι m).map (π_et i) ≫ (toEtaleIso W).hom).op (P.map (toEtaleIso W).inv.op t_et) = _
    rw [hP_comp, Category.assoc, (toEtaleIso W).hom_inv_id, Category.comp_id]
  calc P.map v.op (P.map u.op t)
      = P.map (v ≫ u).op t := hP_comp v u t
    _ = P.map (w ≫ ((ι m).map (π_et i) ≫ (toEtaleIso W).hom)).op t := by rw [hwπ]
    _ = P.map w.op (P.map ((ι m).map (π_et i) ≫ (toEtaleIso W).hom).op t) := (hP_comp w _ t).symm
    _ = P.map w.op (x ((ι m).map (π_et i) ≫ (toEtaleIso W).hom) (hmem i)) := by rw [ht_π]
    _ = P.map v.op (x u hu) := (hx _ _ hu (hmem i) hwπ.symm).symm



end HodgeAtoms.Stack
