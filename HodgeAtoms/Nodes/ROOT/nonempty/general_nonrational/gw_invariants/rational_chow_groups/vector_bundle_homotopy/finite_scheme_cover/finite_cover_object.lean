module

public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.map_map_op
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.stack_glue_two_opens
import StacksFrontier.AlgebraicGeometry.FiniteFactorization.ExtendFiniteSurjective
import Mathlib.AlgebraicGeometry.Cover.Open

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

section
variable (X : StackInGroupoids.{u}) (F : Scheme.{u}ᵒᵖ ⥤ Type u)
  (c : ∀ W : Scheme.{u}, X.toSchPseudofunctor.obj (.mk (op W)) → F.obj (op W))

/-- After a finite surjective cover of `U`, the section `m` comes from an object of the stack. -/
private def HasLift (U : Scheme.{u}) (m : F.obj (op U)) : Prop :=
  ∃ (T : Scheme.{u}) (h : T ⟶ U) (x : X.toSchPseudofunctor.obj (.mk (op T))),
    IsFinite h ∧ Surjective h ∧ c T x = F.map h.op m

variable {X F c}

private theorem HasLift.of_iso {U U' : Scheme.{u}} {m : F.obj (op U)} (h : HasLift X F c U m)
    (φ : U' ≅ U) : HasLift X F c U' (F.map φ.hom.op m) := by
  obtain ⟨T, h, x, h₁, h₂, h₃⟩ := h
  refine ⟨T, h ≫ φ.inv, x, inferInstance, inferInstance, ?_⟩
  rw [h₃, map_map_op, Category.assoc, φ.inv_hom_id, Category.comp_id]

private theorem nonempty_iso_comp {A B B' C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (a' : A ⟶ B') (b' : B' ⟶ C) (h : a ≫ b = a' ≫ b')
    (x : X.toSchPseudofunctor.obj (.mk (op C))) :
    Nonempty ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj x) ≅
      (X.toSchPseudofunctor.map a'.op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map b'.op.toLoc).toFunctor.obj x)) :=
  ⟨((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp' b.op.toLoc a.op.toLoc
      (a ≫ b).op.toLoc rfl)).app x).symm ≪≫
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp' b'.op.toLoc a'.op.toLoc
      (a ≫ b).op.toLoc (by rw [h]; rfl))).app x⟩

private theorem sheaf_ext_two (hF : Presheaf.IsSheaf Scheme.fppfTopology F) {S : Scheme.{u}}
    (O₁ O₂ : S.Opens) (hO : O₁ ⊔ O₂ = ⊤) {a b : F.obj (op S)}
    (h₁ : F.map O₁.ι.op a = F.map O₁.ι.op b) (h₂ : F.map O₂.ι.op a = F.map O₂.ι.op b) :
    a = b := by
  let O : Bool → S.Opens := fun i => Bool.rec O₂ O₁ i
  have hO' : (⨆ i, O i) = ⊤ := by rw [iSup_bool_eq]; exact hO
  have hcov : Sieve.ofArrows (fun b => (O b).toScheme) (fun b => (O b).ι) ∈
      Scheme.fppfTopology S :=
    Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage S
      (S.openCoverOfIsOpenCover O hO').mem_grothendieckTopology
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).mp hF _ hcov).isSeparatedFor
  refine hs.ext ?_
  rintro Y f ⟨_, k, _, ⟨i⟩, rfl⟩
  rw [← map_map_op, ← map_map_op]
  cases i
  · exact congrArg _ h₂
  · exact congrArg _ h₁

/-- A finite surjective cover of a quasi-compact open extends to the whole scheme, and gives
lifts over every scheme that factors through the extension. -/
private theorem HasLift.extend
    (hmap : ∀ {W' W : Scheme.{u}} (g : W' ⟶ W) (x : X.toSchPseudofunctor.obj (.mk (op W))),
      c W' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = F.map g.op (c W x))
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {m : F.obj (op S)}
    {W : S.Opens} (hWc : IsCompact (W : Set S)) (h : HasLift X F c W (F.map W.ι.op m)) :
    ∃ (N₁ : Scheme.{u}) (g₁ : N₁ ⟶ S), IsFinite g₁ ∧ Surjective g₁ ∧
      ∀ (N : Scheme.{u}) (k : N ⟶ N₁) (g : N ⟶ S), k ≫ g₁ = g →
        ∃ y : X.toSchPseudofunctor.obj (.mk (op (g ⁻¹ᵁ W).toScheme)),
          c _ y = F.map ((g ⁻¹ᵁ W).ι ≫ g).op m := by
  obtain ⟨T, h, x, _, _, hx⟩ := h
  obtain ⟨N₁, g₁, h₁, h₂, e, he⟩ :=
    Stacks.FiniteFactorization.exists_finite_surjective_extension W hWc h
  refine ⟨N₁, g₁, h₁, h₂, fun N k g hk => ?_⟩
  have hw : ((g ⁻¹ᵁ W).ι ≫ k) ≫ g₁ = (g ∣_ W) ≫ W.ι := by
    rw [Category.assoc, hk, morphismRestrict_ι]
  let a : (g ⁻¹ᵁ W).toScheme ⟶ T := pullback.lift ((g ⁻¹ᵁ W).ι ≫ k) (g ∣_ W) hw ≫ e.hom
  have ha : a ≫ h = g ∣_ W := by rw [Category.assoc, he, pullback.lift_snd]
  refine ⟨(X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x, ?_⟩
  rw [hmap, hx, map_map_op, map_map_op, ha, morphismRestrict_ι]

private theorem HasLift.glue (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hiso : ∀ (W : Scheme.{u}) (x y : X.toSchPseudofunctor.obj (.mk (op W))),
      Nonempty (x ≅ y) → c W x = c W y)
    (hmap : ∀ {W' W : Scheme.{u}} (g : W' ⟶ W) (x : X.toSchPseudofunctor.obj (.mk (op W))),
      c W' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = F.map g.op (c W x))
    (hisom : ∀ (W : Scheme.{u}) (x y : X.toSchPseudofunctor.obj (.mk (op W))), c W x = c W y →
      ∃ (Z : Scheme.{u}) (g : Z ⟶ W), IsFinite g ∧ Surjective g ∧
        Nonempty ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x ≅
          (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y))
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {m : F.obj (op S)}
    {W₁ W₂ : S.Opens} (hW : W₁ ⊔ W₂ = ⊤)
    (hc₁ : IsCompact (W₁ : Set S)) (hc₂ : IsCompact (W₂ : Set S))
    (h₁ : HasLift X F c W₁ (F.map W₁.ι.op m)) (h₂ : HasLift X F c W₂ (F.map W₂.ι.op m)) :
    HasLift X F c S m := by
  obtain ⟨N₁, g₁, _, _, H₁⟩ := h₁.extend hmap hc₁
  obtain ⟨N₂, g₂, _, _, H₂⟩ := h₂.extend hmap hc₂
  obtain ⟨N, g, hgf, hgs, k₁, k₂, hk₁, hk₂⟩ : ∃ (N : Scheme.{u}) (g : N ⟶ S),
      IsFinite g ∧ Surjective g ∧ ∃ (k₁ : N ⟶ N₁) (k₂ : N ⟶ N₂), k₁ ≫ g₁ = g ∧ k₂ ≫ g₂ = g :=
    ⟨pullback g₁ g₂, pullback.fst g₁ g₂ ≫ g₁, inferInstance, inferInstance, pullback.fst _ _,
      pullback.snd _ _, rfl, pullback.condition.symm⟩
  obtain ⟨y₁, hy₁⟩ := H₁ N k₁ g hk₁
  obtain ⟨y₂, hy₂⟩ := H₂ N k₂ g hk₂
  have : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace g
  have : QuasiSeparatedSpace N := quasiSeparatedSpace_of_quasiSeparated g
  have hO : g ⁻¹ᵁ W₁ ⊔ g ⁻¹ᵁ W₂ = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hW]; rfl
  have hO₁ : IsCompact (g ⁻¹ᵁ W₁ : Set N) := g.isCompact_preimage hc₁
  have hO₂ : IsCompact (g ⁻¹ᵁ W₂ : Set N) := g.isCompact_preimage hc₂
  generalize g ⁻¹ᵁ W₁ = O₁ at *
  generalize g ⁻¹ᵁ W₂ = O₂ at *
  have hD : IsCompact ((O₁ ⊓ O₂ : N.Opens) : Set N) :=
    hO₁.inter_of_isOpen hO₂ O₁.isOpen O₂.isOpen
  obtain ⟨Z, r, _, _, ⟨φ⟩⟩ := hisom (O₁ ⊓ O₂ : N.Opens).toScheme
    ((X.toSchPseudofunctor.map (N.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁)).op.toLoc).toFunctor.obj y₁)
    ((X.toSchPseudofunctor.map (N.homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂)).op.toLoc).toFunctor.obj y₂)
    (by rw [hmap, hmap, hy₁, hy₂, map_map_op, map_map_op, Scheme.homOfLE_ι_assoc,
          Scheme.homOfLE_ι_assoc])
  obtain ⟨N', g', _, _, e, he⟩ :=
    Stacks.FiniteFactorization.exists_finite_surjective_extension (O₁ ⊓ O₂) hD r
  let b : (g' ⁻¹ᵁ (O₁ ⊓ O₂)).toScheme ⟶ Z :=
    pullback.lift (g' ⁻¹ᵁ (O₁ ⊓ O₂)).ι (g' ∣_ (O₁ ⊓ O₂)) (morphismRestrict_ι _ _).symm ≫ e.hom
  have hb : b ≫ r = g' ∣_ (O₁ ⊓ O₂) := by rw [Category.assoc, he, pullback.lift_snd]
  have hl : N'.homOfLE (inf_le_left : g' ⁻¹ᵁ O₁ ⊓ g' ⁻¹ᵁ O₂ ≤ g' ⁻¹ᵁ O₁) ≫ (g' ∣_ O₁) =
      (g' ∣_ (O₁ ⊓ O₂)) ≫ N.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁) := by
    refine (cancel_mono O₁.ι).1 ?_
    have e₁ : (N'.homOfLE (inf_le_left : g' ⁻¹ᵁ O₁ ⊓ g' ⁻¹ᵁ O₂ ≤ g' ⁻¹ᵁ O₁) ≫ (g' ∣_ O₁)) ≫ O₁.ι =
        (g' ⁻¹ᵁ O₁ ⊓ g' ⁻¹ᵁ O₂).ι ≫ g' := by
      rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    have e₂ : ((g' ∣_ (O₁ ⊓ O₂)) ≫ N.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁)) ≫ O₁.ι =
        (g' ⁻¹ᵁ (O₁ ⊓ O₂)).ι ≫ g' := by
      rw [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
    exact e₁.trans e₂.symm
  have hr : N'.homOfLE (inf_le_right : g' ⁻¹ᵁ O₁ ⊓ g' ⁻¹ᵁ O₂ ≤ g' ⁻¹ᵁ O₂) ≫ (g' ∣_ O₂) =
      (g' ∣_ (O₁ ⊓ O₂)) ≫ N.homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂) := by
    refine (cancel_mono O₂.ι).1 ?_
    have e₁ : (N'.homOfLE (inf_le_right : g' ⁻¹ᵁ O₁ ⊓ g' ⁻¹ᵁ O₂ ≤ g' ⁻¹ᵁ O₂) ≫ (g' ∣_ O₂)) ≫ O₂.ι =
        (g' ⁻¹ᵁ O₁ ⊓ g' ⁻¹ᵁ O₂).ι ≫ g' := by
      rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    have e₂ : ((g' ∣_ (O₁ ⊓ O₂)) ≫ N.homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂)) ≫ O₂.ι =
        (g' ⁻¹ᵁ (O₁ ⊓ O₂)).ι ≫ g' := by
      rw [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
    exact e₁.trans e₂.symm
  obtain ⟨α₁⟩ := nonempty_iso_comp (X := X) _ _ _ _ hl y₁
  obtain ⟨α₂⟩ := nonempty_iso_comp (X := X) _ _ _ _ hr y₂
  obtain ⟨β₁⟩ := nonempty_iso_comp (X := X) (g' ∣_ (O₁ ⊓ O₂)) (𝟙 _) b r
    (by rw [Category.comp_id, hb])
    ((X.toSchPseudofunctor.map (N.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁)).op.toLoc).toFunctor.obj y₁)
  obtain ⟨β₂⟩ := nonempty_iso_comp (X := X) (g' ∣_ (O₁ ⊓ O₂)) (𝟙 _) b r
    (by rw [Category.comp_id, hb])
    ((X.toSchPseudofunctor.map (N.homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂)).op.toLoc).toFunctor.obj y₂)
  let ι₁ := (X.toSchPseudofunctor.map (g' ∣_ (O₁ ⊓ O₂)).op.toLoc).toFunctor.mapIso
    ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op (O₁ ⊓ O₂ : N.Opens).toScheme)))).app
      ((X.toSchPseudofunctor.map
        (N.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁)).op.toLoc).toFunctor.obj y₁))
  let ι₂ := (X.toSchPseudofunctor.map (g' ∣_ (O₁ ⊓ O₂)).op.toLoc).toFunctor.mapIso
    ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op (O₁ ⊓ O₂ : N.Opens).toScheme)))).app
      ((X.toSchPseudofunctor.map
        (N.homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂)).op.toLoc).toFunctor.obj y₂))
  obtain ⟨y, hyl, hyr⟩ := exists_glue_two_opens X (g' ⁻¹ᵁ O₁) (g' ⁻¹ᵁ O₂)
    (by rw [← Scheme.Hom.preimage_sup, hO]; rfl)
    ((X.toSchPseudofunctor.map (g' ∣_ O₁).op.toLoc).toFunctor.obj y₁)
    ((X.toSchPseudofunctor.map (g' ∣_ O₂).op.toLoc).toFunctor.obj y₂)
    (α₁ ≪≫ ι₁.symm ≪≫ β₁ ≪≫ (X.toSchPseudofunctor.map b.op.toLoc).toFunctor.mapIso φ ≪≫
      β₂.symm ≪≫ ι₂ ≪≫ α₂.symm)
  refine ⟨N', g' ≫ g, y, inferInstance, inferInstance, ?_⟩
  refine sheaf_ext_two hF _ _ (by rw [← Scheme.Hom.preimage_sup, hO]; rfl :
    g' ⁻¹ᵁ O₁ ⊔ g' ⁻¹ᵁ O₂ = ⊤) ?_ ?_
  · rw [← hmap, hiso _ _ _ hyl, hmap, hy₁, map_map_op, map_map_op, morphismRestrict_ι_assoc]
  · rw [← hmap, hiso _ _ _ hyr, hmap, hy₂, map_map_op, map_map_op, morphismRestrict_ι_assoc]

private theorem HasLift.of_range {S U U' : Scheme.{u}} {m : F.obj (op S)} (j : U ⟶ S) (j' : U' ⟶ S)
    [IsOpenImmersion j] [IsOpenImmersion j'] (hj : Set.range j' = Set.range j)
    (h : HasLift X F c U (F.map j.op m)) : HasLift X F c U' (F.map j'.op m) := by
  have := h.of_iso (IsOpenImmersion.isoOfRangeEq j' j hj)
  rwa [map_map_op, IsOpenImmersion.isoOfRangeEq_hom_fac] at this

end

/-- Let `c` be a map from the objects of a stack `X` to an fppf sheaf `F` such that two objects
with the same image become isomorphic after a finite surjective cover. If a section `m` of `F` over
a quasi-compact quasi-separated scheme `S` comes, on the members of a finite quasi-compact open
cover and after finite surjective covers of them, from objects of `X`, then it comes from an object
of `X` after a finite surjective cover of `S`. -/
theorem exists_finiteCover_object (X : StackInGroupoids.{u}) (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (c : ∀ W : Scheme.{u}, X.toSchPseudofunctor.obj (.mk (op W)) → F.obj (op W))
    (hiso : ∀ (W : Scheme.{u}) (x y : X.toSchPseudofunctor.obj (.mk (op W))),
      Nonempty (x ≅ y) → c W x = c W y)
    (hmap : ∀ {W' W : Scheme.{u}} (g : W' ⟶ W) (x : X.toSchPseudofunctor.obj (.mk (op W))),
      c W' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = F.map g.op (c W x))
    (hisom : ∀ (W : Scheme.{u}) (x y : X.toSchPseudofunctor.obj (.mk (op W))), c W x = c W y →
      ∃ (Z : Scheme.{u}) (g : Z ⟶ W), IsFinite g ∧ Surjective g ∧
        Nonempty ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x ≅
          (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y))
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] (m : F.obj (op S))
    {J : Type u} [Finite J] [Nonempty J] (W : J → S.Opens) (hcov : (⨆ i, W i) = ⊤)
    (hWc : ∀ i, IsCompact (W i : Set S))
    (hloc : ∀ i, ∃ (T : Scheme.{u}) (h : T ⟶ (W i).toScheme)
      (x : X.toSchPseudofunctor.obj (.mk (op T))),
      IsFinite h ∧ Surjective h ∧ c T x = F.map (h ≫ (W i).ι).op m) :
    ∃ (N : Scheme.{u}) (g : N ⟶ S) (y : X.toSchPseudofunctor.obj (.mk (op N))),
      IsFinite g ∧ Surjective g ∧ c N y = F.map g.op m := by
  classical
  have := Fintype.ofFinite J
  have hstep : ∀ W₁ W₂ : S.Opens, IsCompact (W₁ : Set S) → IsCompact (W₂ : Set S) →
      HasLift X F c W₁ (F.map W₁.ι.op m) → HasLift X F c W₂ (F.map W₂.ι.op m) →
      HasLift X F c (W₁ ⊔ W₂ : S.Opens) (F.map (W₁ ⊔ W₂).ι.op m) := by
    intro W₁ W₂ hc₁ hc₂ h₁ h₂
    have hUc : IsCompact ((W₁ ⊔ W₂ : S.Opens) : Set S) := hc₁.union hc₂
    have hle₁ : W₁ ≤ W₁ ⊔ W₂ := le_sup_left
    have hle₂ : W₂ ≤ W₁ ⊔ W₂ := le_sup_right
    have hsup : (W₁ ⊔ W₂).ι ⁻¹ᵁ W₁ ⊔ (W₁ ⊔ W₂).ι ⁻¹ᵁ W₂ = ⊤ := by
      rw [← Scheme.Hom.preimage_sup]; exact Scheme.Opens.ι_preimage_self _
    generalize W₁ ⊔ W₂ = U at *
    have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hUc
    have : QuasiSeparatedSpace U.toScheme := quasiSeparatedSpace_of_quasiSeparated U.ι
    have hr : ∀ V : S.Opens, V ≤ U →
        Set.range ((U.ι ⁻¹ᵁ V).ι ≫ U.ι) = Set.range V.ι := by
      intro V hV
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
        Scheme.Opens.range_ι]
      ext p
      exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hp => ⟨⟨p, hV hp⟩, hp, rfl⟩⟩
    have hpc : ∀ V : S.Opens, IsCompact (V : Set S) →
        IsCompact ((U.ι ⁻¹ᵁ V : U.toScheme.Opens) : Set U.toScheme) := fun V hV =>
      U.ι.isCompact_preimage hV
    refine HasLift.glue hF hiso hmap hisom hsup (hpc _ hc₁) (hpc _ hc₂) ?_ ?_
    · rw [map_map_op]; exact h₁.of_range _ _ (hr _ hle₁)
    · rw [map_map_op]; exact h₂.of_range _ _ (hr _ hle₂)
  have hall : ∀ s : Finset J, s.Nonempty → IsCompact ((s.sup W : S.Opens) : Set S) ∧
      HasLift X F c (s.sup W : S.Opens) (F.map (s.sup W).ι.op m) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      rw [Finset.sup_singleton]
      obtain ⟨T, h, x, h₁, h₂, h₃⟩ := hloc i
      exact ⟨hWc i, T, h, x, h₁, h₂, by rw [h₃, map_map_op]⟩
    | cons i s hi hs ih =>
      rw [Finset.sup_cons]
      obtain ⟨T, h, x, h₁, h₂, h₃⟩ := hloc i
      exact ⟨(hWc i).union ih.1, hstep _ _ (hWc i) ih.1
        ⟨T, h, x, h₁, h₂, by rw [h₃, map_map_op]⟩ ih.2⟩
  have huniv := (hall Finset.univ Finset.univ_nonempty).2
  rw [Finset.sup_univ_eq_iSup, hcov] at huniv
  have := HasLift.of_range (U' := S) (m := m) (⊤ : S.Opens).ι (𝟙 S) (by simp) huniv
  rwa [op_id, F.map_id] at this

end HodgeAtoms.Stack
