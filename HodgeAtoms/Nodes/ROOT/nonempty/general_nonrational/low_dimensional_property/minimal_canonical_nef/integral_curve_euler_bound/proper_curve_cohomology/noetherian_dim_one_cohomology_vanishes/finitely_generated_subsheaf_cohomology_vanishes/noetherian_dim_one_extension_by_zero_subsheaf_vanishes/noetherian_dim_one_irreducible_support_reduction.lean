module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Irreducible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing
import Oka.Topology.Sheaves.Cohomology.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_cohomology_vanishes.noetherian_dim_one_extension_by_zero_subsheaf_vanishes.dim_one_subsheaf_extension_zero_exact_sequence_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence.extension_by_zero_stalks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.integer_extension_by_zero_native_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.extend_by_zero_constant_sheaf_iso

@[expose] public section

open CategoryTheory TopCat TopologicalSpace

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_cohomology_vanishes.noetherian_dim_one_extension_by_zero_subsheaf_vanishes.noetherian_dim_one_irreducible_support_reduction"]
theorem noetherian_dim_one_irreducible_support_reduction
    {T : TopCat.{u}} [NoetherianSpace T]
    (hdim : topologicalKrullDim T ≤ 1)
    (hcomponents : ∃ C₁ C₂ : Set T,
      C₁ ∈ irreducibleComponents T ∧ C₂ ∈ irreducibleComponents T ∧ C₁ ≠ C₂)
    (U : Opens T) (R : T.Sheaf AddCommGrpCat.{u})
    (m : R ⟶ integerExtensionByZero U) [Mono m]
    (p : ℕ) (hp : 2 ≤ p)
    (hind : ∀ (D : Set T) (hD : IsClosed D)
        (hDproper : D ≠ (Set.univ : Set T)),
      letI : TopologicalSpace D :=
        TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace T)
      let i : TopCat.of D ⟶ T :=
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      let U_D : Opens (TopCat.of D) := (Opens.map i).obj U
      ∀ (S : (TopCat.of D).Sheaf AddCommGrpCat.{u})
        (mD : S ⟶ integerExtensionByZero U_D) [Mono mD],
        Subsingleton (CategoryTheory.Sheaf.H S p)) :
    Subsingleton (CategoryTheory.Sheaf.H R p) := by
  classical
  open Opposite CategoryTheory.Limits in
  have hpullback_mono : ∀ (D : Set T),
      let i : TopCat.of D ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
      let U_D : Opens (TopCat.of D) := (Opens.map i).obj U
      ∀ (G : T.Sheaf AddCommGrpCat.{u}) (mG : G ⟶ integerExtensionByZero U) [Mono mG],
        ∃ mD : (Sheaf.pullback AddCommGrpCat.{u} i).obj G ⟶ integerExtensionByZero U_D,
          Mono mD := by
    intro D i U_D G mG hmG
    let A : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    let C_T : T.Sheaf AddCommGrpCat.{u} :=
      (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj A
    let C_D : (TopCat.of D).Sheaf AddCommGrpCat.{u} :=
      (constantSheaf (Opens.grothendieckTopology (TopCat.of D)) AddCommGrpCat.{u}).obj A
    let eC : (Sheaf.pullback AddCommGrpCat.{u} i).obj C_T ≅ C_D :=
      (TopCat.Sheaf.pullbackConstantSheafIso i).app A
    let adj := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i
    let c : C_T ⟶ (Sheaf.pushforward AddCommGrpCat.{u} i).obj C_D :=
      adj.homEquiv C_T C_D eC.hom
    -- The supported subgroup presentation used in the stalk comparison.
    let subT : ∀ V : Opens T, AddSubgroup (C_T.obj.obj (op V)) := fun V =>
      @ite _ (V ≤ U) (Classical.propDecidable _) ⊤ ⊥
    let PT : T.Presheaf AddCommGrpCat.{u} :=
      { obj := fun V => AddCommGrpCat.of (subT V.unop)
        map := fun {V V'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((C_T.obj.map f).hom.comp (subT V.unop).subtype)
            (subT V'.unop)
            (fun x => by
              by_cases hVU : V.unop ≤ U
              · have hV'U : V'.unop ≤ U := f.unop.le.trans hVU
                simp [subT, hV'U]
              · have hx0 : (x : C_T.obj.obj V) = 0 := by
                  simpa [subT, hVU] using x.2
                simp [hx0]))
        map_id := fun V => by ext x; simp
        map_comp := fun f g => by ext x; simp }
    let subD : ∀ V : Opens (TopCat.of D), AddSubgroup (C_D.obj.obj (op V)) := fun V =>
      @ite _ (V ≤ U_D) (Classical.propDecidable _) ⊤ ⊥
    let PD : (TopCat.of D).Presheaf AddCommGrpCat.{u} :=
      { obj := fun V => AddCommGrpCat.of (subD V.unop)
        map := fun {V V'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((C_D.obj.map f).hom.comp (subD V.unop).subtype)
            (subD V'.unop)
            (fun x => by
              by_cases hVU : V.unop ≤ U_D
              · have hV'U : V'.unop ≤ U_D := f.unop.le.trans hVU
                simp [subD, hV'U]
              · have hx0 : (x : C_D.obj.obj V) = 0 := by
                  simpa [subD, hVU] using x.2
                simp [hx0]))
        map_id := fun V => by ext x; simp
        map_comp := fun f g => by ext x; simp }
    let J_T := (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj PT
    let J_D :=
      (presheafToSheaf (Opens.grothendieckTopology (TopCat.of D)) AddCommGrpCat.{u}).obj PD
    let eT : J_T ≅ integerExtensionByZero U := by
      rw [integerExtensionByZero_eq]
      exact (presheafToSheaf _ _).mapIso (openSupportedSubgroupPresheafIso U C_T.obj) ≪≫
        (extendByZero_constantSheaf_iso_sheafify U A).some.symm
    let eD : J_D ≅ integerExtensionByZero U_D := by
      rw [integerExtensionByZero_eq]
      exact (presheafToSheaf _ _).mapIso (openSupportedSubgroupPresheafIso U_D C_D.obj) ≪≫
        (extendByZero_constantSheaf_iso_sheafify U_D A).some.symm
    let ι₀T : PT ⟶ C_T.obj :=
      { app := fun V => AddCommGrpCat.ofHom (subT V.unop).subtype
        naturality := fun V V' f => by ext x; rfl }
    let ιT : J_T ⟶ C_T :=
      ⟨sheafifyLift (Opens.grothendieckTopology T) ι₀T C_T.property⟩
    let ι₀D : PD ⟶ C_D.obj :=
      { app := fun V => AddCommGrpCat.ofHom (subD V.unop).subtype
        naturality := fun V V' f => by ext x; rfl }
    let ιD : J_D ⟶ C_D :=
      ⟨sheafifyLift (Opens.grothendieckTopology (TopCat.of D)) ι₀D C_D.property⟩
    let α₀ : PT ⟶ (Presheaf.pushforward AddCommGrpCat.{u} i).obj PD :=
      { app := fun V => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((c.hom.app V).hom.comp (subT V.unop).subtype)
            (subD ((Opens.map i).obj V.unop))
            (fun x => by
              by_cases hVU : V.unop ≤ U
              · have hV'U : (Opens.map i).obj V.unop ≤ U_D := fun z hz => hVU hz
                simp only [subD, ite_eq_left hV'U]
                exact AddSubgroup.mem_top _
              · have hx0 : (x : C_T.obj.obj V) = 0 := by
                  simpa [subT, hVU] using x.2
                show (c.hom.app V).hom (x : C_T.obj.obj V) ∈ subD ((Opens.map i).obj V.unop)
                rw [hx0, map_zero]
                exact zero_mem _))
        naturality := fun V V' f => by
          ext x
          exact Subtype.ext (ConcreteCategory.congr_hom (c.hom.naturality f) x.1) }
    let α : PT ⟶ ((Sheaf.pushforward AddCommGrpCat.{u} i).obj (J_D)).obj :=
      α₀ ≫ (Presheaf.pushforward AddCommGrpCat.{u} i).map
        (toSheafify (Opens.grothendieckTopology (TopCat.of D)) PD)
    let β : J_T ⟶
        (Sheaf.pushforward AddCommGrpCat.{u} i).obj (J_D) :=
      ⟨sheafifyLift (Opens.grothendieckTopology T) α
        ((Sheaf.pushforward AddCommGrpCat.{u} i).obj (J_D)).property⟩
    let γ : (Sheaf.pullback AddCommGrpCat.{u} i).obj (J_T) ⟶
        J_D :=
      (adj.homEquiv (J_T) (J_D)).symm β
    have hsq_adj : β ≫ (Sheaf.pushforward AddCommGrpCat.{u} i).map ιD = ιT ≫ c := by
      apply CategoryTheory.Sheaf.hom_ext
      refine (sheafifyLift_unique (Opens.grothendieckTopology T)
          (α ≫ ((Sheaf.pushforward AddCommGrpCat.{u} i).map ιD).hom)
          ((Sheaf.pushforward AddCommGrpCat.{u} i).obj C_D).property
          (β ≫ (Sheaf.pushforward AddCommGrpCat.{u} i).map ιD).hom ?_).trans
        (sheafifyLift_unique (Opens.grothendieckTopology T)
          (α ≫ ((Sheaf.pushforward AddCommGrpCat.{u} i).map ιD).hom)
          ((Sheaf.pushforward AddCommGrpCat.{u} i).obj C_D).property
          (ιT ≫ c).hom ?_).symm
      · calc toSheafify (Opens.grothendieckTopology T) PT ≫
              (β ≫ (Sheaf.pushforward AddCommGrpCat.{u} i).map ιD).hom
          _ = (toSheafify (Opens.grothendieckTopology T) PT ≫ β.hom) ≫
              ((Sheaf.pushforward AddCommGrpCat.{u} i).map ιD).hom := (Category.assoc _ _ _).symm
          _ = α ≫ ((Sheaf.pushforward AddCommGrpCat.{u} i).map ιD).hom :=
              congrArg (· ≫ _) (toSheafify_sheafifyLift _ _ _)
      · have h1 : toSheafify (Opens.grothendieckTopology T) PT ≫ ιT.hom = ι₀T :=
          toSheafify_sheafifyLift _ _ _
        have h2 : toSheafify (Opens.grothendieckTopology (TopCat.of D)) PD ≫ ιD.hom = ι₀D :=
          toSheafify_sheafifyLift _ _ _
        have hα : α ≫ ((Sheaf.pushforward AddCommGrpCat.{u} i).map ιD).hom = ι₀T ≫ c.hom := by
          ext V x
          exact ConcreteCategory.congr_hom
            (congrArg (fun f => f.app (op ((Opens.map i).obj V.unop))) h2)
            ((α₀.app V).hom x)
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans hα.symm
    have hsq : γ ≫ ιD = (Sheaf.pullback AddCommGrpCat.{u} i).map ιT ≫ eC.hom := by
      apply (adj.homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, hsq_adj,
        Adjunction.homEquiv_naturality_left]
    have hιT_mono : Mono ιT := by
      rw [TopCat.Presheaf.mono_iff_stalk_mono]
      intro x
      obtain ⟨hiso, hzero⟩ := HodgeAtoms.extension_by_zero_stalks U C_T
      by_cases hx : x ∈ U
      · have : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ιT.hom) := hiso x hx
        infer_instance
      · apply Preadditive.mono_of_cancel_zero
        intro Z f _
        exact (hzero x hx).eq_of_tgt f 0
    have : PreservesFiniteLimits (TopCat.Sheaf.pullbackAb i) :=
      TopCat.Sheaf.instPreservesFiniteLimitsAbSheafPullbackAb i
    have : PreservesLimitsOfShape WalkingCospan (TopCat.Sheaf.pullbackAb i) :=
      PreservesFiniteLimits.preservesFiniteLimits WalkingCospan
    have : (TopCat.Sheaf.pullbackAb i).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape (TopCat.Sheaf.pullbackAb i)
    have hpull_mono_ιT : Mono ((Sheaf.pullback AddCommGrpCat.{u} i).map ιT) :=
      Functor.map_mono (TopCat.Sheaf.pullbackAb i) ιT
    have hcomp_mono : Mono (γ ≫ ιD) := by
      rw [hsq]
      exact mono_comp _ _
    have hγ_mono : Mono γ := mono_of_mono γ ιD
    let mOld : G ⟶ J_T := mG ≫ eT.inv
    have : Mono mOld := mono_comp _ _
    have : Mono ((Sheaf.pullback AddCommGrpCat.{u} i).map mOld) :=
      Functor.map_mono (TopCat.Sheaf.pullbackAb i) mOld
    exact ⟨((Sheaf.pullback AddCommGrpCat.{u} i).map mOld ≫ γ) ≫ eD.hom,
      mono_comp _ _⟩
  -- Split off one irreducible component `A = C₁` and the union `Y` of the remaining components.
  obtain ⟨C₁, C₂, hC₁, hC₂, hCne⟩ := hcomponents
  let A : Set T := C₁
  let Y : Set T := ⋃₀ (irreducibleComponents T \ {C₁})
  have hA : IsClosed A := isClosed_of_mem_irreducibleComponents C₁ hC₁
  have hAproper : A ≠ (Set.univ : Set T) := by
    intro hAu
    have hsub : C₂ ⊆ C₁ := by rw [show C₁ = Set.univ from hAu]; exact Set.subset_univ _
    have hC₁C₂ : C₁ ⊆ C₂ := hC₂.2 hC₁.1 hsub
    exact hCne (Set.Subset.antisymm hC₁C₂ hsub)
  have hfin : (irreducibleComponents T \ {C₁}).Finite :=
    NoetherianSpace.finite_irreducibleComponents.sdiff
  have hY : IsClosed Y :=
    hfin.isClosed_sUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  have hYproper : Y ≠ (Set.univ : Set T) := by
    intro hYu
    have hC₁sub : C₁ ⊆ ⋃₀ (irreducibleComponents T \ {C₁}) := by
      rw [show ⋃₀ (irreducibleComponents T \ {C₁}) = Set.univ from hYu]
      exact Set.subset_univ _
    have hex : ∃ C ∈ irreducibleComponents T \ {C₁}, C₁ ⊆ C := by
      obtain ⟨C, hCmem, hCsub⟩ := (isIrreducible_iff_sUnion_isClosed.mp hC₁.1) hfin.toFinset
        (fun z hz => isClosed_of_mem_irreducibleComponents z (hfin.mem_toFinset.mp hz).1)
        (by simpa [hfin.coe_toFinset] using hC₁sub)
      exact ⟨C, hfin.mem_toFinset.mp hCmem, hCsub⟩
    obtain ⟨C, ⟨hCmem, hCneq⟩, hC₁C⟩ := hex
    have hCC₁ : C ⊆ C₁ := hC₁.2 hCmem.1 hC₁C
    exact hCneq (Set.Subset.antisymm hCC₁ hC₁C)
  have hAY : ∀ x : T, x ∉ A → x ∈ Y := by
    intro x hxA
    refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩,
      mem_irreducibleComponent⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    exact hxA (show x ∈ C₁ from heq ▸ mem_irreducibleComponent)
  -- Apply the open-closed exact sequence for `(Y, R)`.
  let W : Opens T := ⟨Yᶜ, hY.isOpen_compl⟩
  let sub : ∀ V : Opens T, AddSubgroup (R.obj.obj (op V)) := fun V =>
    @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
  let P : T.Presheaf AddCommGrpCat.{u} :=
    { obj := fun V => AddCommGrpCat.of (sub V.unop)
      map := fun {V V'} f => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict ((R.obj.map f).hom.comp (sub V.unop).subtype) (sub V'.unop)
          (fun x => by
            by_cases hVW : V.unop ≤ W
            · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
              simp [sub, hV'W]
            · have hx0 : (x : R.obj.obj V) = 0 := by
                simpa [sub, hVW] using x.2
              simp [hx0]))
      map_id := fun V => by ext x; simp
      map_comp := fun f g => by ext x; simp }
  let J : T.Sheaf AddCommGrpCat.{u} :=
    (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj P
  let ι₀ : P ⟶ R.obj :=
    { app := fun V => AddCommGrpCat.ofHom (sub V.unop).subtype
      naturality := fun V V' f => by ext x; rfl }
  let ι : J ⟶ R := ⟨sheafifyLift (Opens.grothendieckTopology T) ι₀ R.property⟩
  obtain ⟨hzero, hexact, -, hJzero, -, -⟩ := HodgeAtoms.open_closed_exact_sequence Y hY R
  have hJ : ∀ x : T, x ∉ A → IsZero (Presheaf.stalk J.obj x) := by
    intro x hxA
    apply hJzero x
    intro hxW
    exact hxW (hAY x hxA)
  have hι_mono : Mono ι := hexact.mono_f
  have hmJ_mono : Mono (ι ≫ m) := mono_comp ι m
  obtain ⟨mA, hmA⟩ := hpullback_mono A J (ι ≫ m)
  obtain ⟨mY, hmY⟩ := hpullback_mono Y R m
  have hAcoh : Subsingleton (CategoryTheory.Sheaf.H
      ((Sheaf.pullback AddCommGrpCat.{u}
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of A ⟶ T)).obj J) p) :=
    hind A hA hAproper _ mA
  have hYcoh : Subsingleton (CategoryTheory.Sheaf.H
      ((Sheaf.pullback AddCommGrpCat.{u}
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of Y ⟶ T)).obj R) p) :=
    hind Y hY hYproper _ mY
  exact HodgeAtoms.dim_one_subsheaf_extension_zero_exact_sequence_step Y A hY hA R J p
    ι hzero hexact hJ hAcoh hYcoh

end HodgeAtoms
