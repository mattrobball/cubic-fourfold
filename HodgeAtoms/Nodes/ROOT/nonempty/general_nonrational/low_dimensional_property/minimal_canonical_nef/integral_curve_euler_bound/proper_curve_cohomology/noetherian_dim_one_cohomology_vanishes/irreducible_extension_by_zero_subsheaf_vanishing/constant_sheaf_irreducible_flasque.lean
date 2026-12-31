module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Algebra.Category.Grp.Zero

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

/-- On an irreducible topological space `T`, the constant sheaf `A_T` of abelian groups with value
`A` (Mathlib's `constantSheaf`, the sheafification of the constant presheaf) satisfies:
* for every nonempty open `W`, the map `A → A_T(W)` (the unit of the adjunction
  `constantSheaf ⊣ evaluation at ⊤`, giving `A → A_T(T)`, followed by restriction to `W`),
  sending `a` to the constant section `a`, is an isomorphism;
* these maps are compatible with restriction along `W' ≤ W`, so under them restriction is the
  identity of `A`;
* `A_T(∅)` is zero;
* `A_T` is flasque, i.e. all restriction maps `A_T(W) → A_T(W')` are surjective. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.constant_sheaf_irreducible_flasque"]
theorem HodgeAtoms.constant_sheaf_irreducible_flasque (T : TopCat.{u}) [IrreducibleSpace T]
    (A : AddCommGrpCat.{u}) :
    let C : T.Sheaf AddCommGrpCat.{u} :=
      (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj A
    let ι : ∀ W : Opens T, A ⟶ C.obj.obj (op W) := fun W =>
      (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
          (isTerminalTop (α := Opens T))).unit.app A ≫
        C.obj.map (homOfLE (le_top : W ≤ ⊤)).op
    (∀ W : Opens T, (W : Set T).Nonempty → IsIso (ι W)) ∧
    (∀ (W W' : Opens T) (h : W' ≤ W), ι W ≫ C.obj.map (homOfLE h).op = ι W') ∧
    IsZero (C.obj.obj (op ⊥)) ∧
    C.IsFlasque := by
  let C : T.Sheaf AddCommGrpCat.{u} :=
    (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj A
  let ι : ∀ W : Opens T, A ⟶ C.obj.obj (op W) := fun W =>
    (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
        (isTerminalTop (α := Opens T))).unit.app A ≫
      C.obj.map (homOfLE (le_top : W ≤ ⊤)).op
  change
    (∀ W : Opens T, (W : Set T).Nonempty → IsIso (ι W)) ∧
      (∀ (W W' : Opens T) (h : W' ≤ W),
        ι W ≫ C.obj.map (homOfLE h).op = ι W') ∧
      IsZero (C.obj.obj (op ⊥)) ∧ C.IsFlasque
  let J := Opens.grothendieckTopology T
  let K : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
    (Functor.const (Opens T)ᵒᵖ).obj A
  let η : K ⟶ C.obj := toSheafify J K
  have htop :
      (constantSheafAdj J AddCommGrpCat (isTerminalTop (α := Opens T))).unit.app A =
        η.app (op ⊤) := by
    rw [constantSheafAdj, Adjunction.comp_unit_app]
    ext a
    simp only [constantPresheafAdj_unit_app, Category.id_comp]
    rfl
  have hι (W : Opens T) : ι W = η.app (op W) := by
    dsimp only [ι]
    rw [htop]
    ext a
    simpa [K] using (η.naturality_apply (homOfLE (le_top : W ≤ ⊤)).op a).symm
  have hηRestr (W W' : Opens T) (h : W' ≤ W) (a : K.obj (op W)) :
      η.app (op W') a = C.obj.map (homOfLE h).op (η.app (op W) a) := by
    simpa [K] using η.naturality_apply (homOfLE h).op a
  have hrestr (W W' : Opens T) (h : W' ≤ W) :
      ι W ≫ C.obj.map (homOfLE h).op = ι W' := by
    rw [hι W, hι W']
    ext a
    simpa [K] using (η.naturality_apply (homOfLE h).op a).symm
  have hcompose : J.HasSheafCompose (forget AddCommGrpCat.{u}) := inferInstance
  have hpresh : J.PreservesSheafification (forget AddCommGrpCat.{u}) := inferInstance
  have hηLocInj : Presheaf.IsLocallyInjective J η :=
    @Presheaf.isLocallyInjective_toSheafify' _ _ _ _ _ J _ _ _ K
      (inferInstance : HasWeakSheafify J AddCommGrpCat.{u}) hcompose hpresh
  have hηLocSurj : TopCat.Presheaf.IsLocallySurjective η := by
    change Presheaf.IsLocallySurjective J η
    exact @Presheaf.isLocallySurjective_toSheafify' _ _ J _ _ _ _ _ _ K
      (inferInstance : HasWeakSheafify J AddCommGrpCat.{u}) hcompose hpresh
  have hηinj (W : Opens T) (hW : (W : Set T).Nonempty) :
      Function.Injective (η.app (op W)) := by
    intro a b hab
    by_contra hne
    have hsieve : Presheaf.equalizerSieve (F := K) (X := op W) a b = ⊥ := by
      ext V f
      simp [Presheaf.equalizerSieve, K, hne]
    have hcover : Presheaf.equalizerSieve (F := K) (X := op W) a b ∈ J W :=
      Presheaf.equalizerSieve_mem J η a b hab
    rw [hsieve, Opens.mem_grothendieckTopology] at hcover
    obtain ⟨x, hx⟩ := hW
    obtain ⟨V, f, hf, _⟩ := hcover x hx
    simp at hf
  have hηsurj (W : Opens T) (hW : (W : Set T).Nonempty) :
      Function.Surjective (η.app (op W)) := by
    intro s
    have hlocal := (TopCat.Presheaf.isLocallySurjective_iff η).mp hηLocSurj
    obtain ⟨x₀, hx₀⟩ := hW
    obtain ⟨V₀, hV₀, ⟨a₀, ha₀⟩, hx₀V₀⟩ := hlocal W s x₀ hx₀
    have hlocalAt (x : {x : T // x ∈ W}) :
        ∃ V : Opens T, ∃ hV : V ≤ W, ∃ a : K.obj (op V),
          η.app (op V) a = Presheaf.restrictOpen s V hV ∧ x.val ∈ V := by
      rcases hlocal W s x.val x.property with ⟨V, hV, ⟨a, ha⟩, hxV⟩
      exact ⟨V, hV, a, ha, hxV⟩
    choose V hV a hEq hxV using hlocalAt
    have hpre : IsPreirreducible (Set.univ : Set T) :=
      PreirreducibleSpace.isPreirreducible_univ
    have hV₀Nonempty : (V₀ : Set T).Nonempty := ⟨x₀, hx₀V₀⟩
    have hVNonempty (x : {x : T // x ∈ W}) : (V x : Set T).Nonempty :=
      ⟨x.val, hxV x⟩
    have hrestrict_comp (U V Z : Opens T) (h₁ : V ≤ U) (h₂ : Z ≤ V)
        (t : C.obj.obj (op U)) :
        Presheaf.restrictOpen (Presheaf.restrictOpen t V h₁) Z h₂ =
          Presheaf.restrictOpen t Z (le_trans h₂ h₁) := by
      exact Presheaf.restrict_restrict h₂ h₁ t
    have hlocalA₀ (x : {x : T // x ∈ W}) :
        η.app (op (V x)) a₀ = Presheaf.restrictOpen s (V x) (hV x) := by
      have hI : ((V₀ ⊓ V x : Opens T) : Set T).Nonempty := by
        have := hpre (V₀ : Set T) (V x : Set T) V₀.2 (V x).2
          ⟨x₀, Set.mem_univ _, hx₀V₀⟩ ⟨x.val, Set.mem_univ _, hxV x⟩
        simpa using this
      have h₀I :
          η.app (op (V₀ ⊓ V x)) a₀ =
            Presheaf.restrictOpen s (V₀ ⊓ V x) (le_trans inf_le_left hV₀) := by
        calc
          η.app (op (V₀ ⊓ V x)) a₀ =
              Presheaf.restrictOpen (η.app (op V₀) a₀) (V₀ ⊓ V x) inf_le_left :=
            hηRestr V₀ (V₀ ⊓ V x) inf_le_left a₀
          _ = Presheaf.restrictOpen (Presheaf.restrictOpen s V₀ hV₀)
              (V₀ ⊓ V x) inf_le_left := by rw [ha₀]
          _ = Presheaf.restrictOpen s (V₀ ⊓ V x) (le_trans inf_le_left hV₀) := by
            exact hrestrict_comp W V₀ (V₀ ⊓ V x) hV₀ inf_le_left s
      have hI' :
          η.app (op (V₀ ⊓ V x)) (a x) =
            Presheaf.restrictOpen s (V₀ ⊓ V x) (le_trans inf_le_right (hV x)) := by
        calc
          η.app (op (V₀ ⊓ V x)) (a x) =
              Presheaf.restrictOpen (η.app (op (V x)) (a x)) (V₀ ⊓ V x) inf_le_right :=
            hηRestr (V x) (V₀ ⊓ V x) inf_le_right (a x)
          _ = Presheaf.restrictOpen (Presheaf.restrictOpen s (V x) (hV x))
              (V₀ ⊓ V x) inf_le_right := by rw [hEq x]
          _ = Presheaf.restrictOpen s (V₀ ⊓ V x) (le_trans inf_le_right (hV x)) := by
            exact hrestrict_comp W (V x) (V₀ ⊓ V x) (hV x) inf_le_right s
      have hax : a₀ = a x := hηinj (V₀ ⊓ V x) hI (h₀I.trans hI'.symm)
      rw [hax]
      exact hEq x
    refine ⟨a₀, ?_⟩
    apply Presheaf.IsSheaf.section_ext C.property
    intro x hx
    let x' : {x : T // x ∈ W} := ⟨x, hx⟩
    refine ⟨V x', hV x', hxV x', ?_⟩
    calc
      C.obj.map (homOfLE (hV x')).op (η.app (op W) a₀) = η.app (op (V x')) a₀ :=
        (hηRestr W (V x') (hV x') a₀).symm
      _ = Presheaf.restrictOpen s (V x') (hV x') := hlocalA₀ x'
  have hzero : IsZero (C.obj.obj (op (⊥ : Opens T))) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    have hcover : (⊥ : Sieve (⊥ : Opens T)) ∈ J ⊥ := by
      rw [Opens.mem_grothendieckTopology]
      simp
    have hterm : IsTerminal (C.obj.obj (op (⊥ : Opens T))) :=
      CategoryTheory.Sheaf.isTerminalOfBotCover C ⊥ hcover
    exact hterm.hom_ext _ _
  have hflasque : C.IsFlasque := by
    constructor
    intro U V' i
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro s
    let W : Opens T := unop U
    let W' : Opens T := unop V'
    have h : W' ≤ W := leOfHom i.unop
    have hi : i = (homOfLE h).op := Subsingleton.elim _ _
    by_cases hW' : (W' : Set T).Nonempty
    · obtain ⟨a, ha⟩ := hηsurj W' hW' s
      refine ⟨(ι W) a, ?_⟩
      have hcomp : C.obj.map (homOfLE h).op ((ι W) a) = (ι W') a := by
        simpa using congrArg (fun f : A ⟶ C.obj.obj (op W') => f a) (hrestr W W' h)
      rw [hi]
      calc
        C.obj.map (homOfLE h).op ((ι W) a) = (ι W') a := hcomp
        _ = s := by rw [hι W']; exact ha
    · have hW'bot : W' = ⊥ := by
        apply le_antisymm ?_ bot_le
        intro x hx
        exact (hW' ⟨x, hx⟩).elim
      have hzeroV : IsZero (C.obj.obj V') := by
        change IsZero (C.obj.obj (op W'))
        rw [hW'bot]
        exact hzero
      have hs0 : s = 0 :=
        (AddCommGrpCat.subsingleton_of_isZero hzeroV).elim _ _
      refine ⟨0, ?_⟩
      simp [hs0]
  refine ⟨?_, ?_, hzero, hflasque⟩
  · intro W hW
    rw [hι W]
    have hmono : Mono (η.app (op W)) :=
      (AddCommGrpCat.mono_iff_injective _).2 (hηinj W hW)
    have hepi : Epi (η.app (op W)) :=
      (AddCommGrpCat.epi_iff_surjective _).2 (hηsurj W hW)
    exact Balanced.isIso_of_mono_of_epi _
  · intro W W' h
    exact hrestr W W' h
