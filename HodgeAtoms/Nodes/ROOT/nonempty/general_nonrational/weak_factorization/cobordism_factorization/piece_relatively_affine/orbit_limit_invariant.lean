module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.invariant_functions

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.ClosedPointAction
open scoped MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "cp" => IsLocalRing.closedPoint K

/-- The limit of an orbit has the same image as the point under an invariant morphism to a
separated `K`-scheme. -/
@[blueprint "HodgeAtoms.orbitLimit_comp_invariant"]
theorem orbitLimit_comp_invariant {X Y A : Over 𝐒} [ModObj 𝐆 X] [IsReduced A.left]
    [IsSeparated Y.hom] (x : 𝟙_ (Over 𝐒) ⟶ X) (j : 𝐆 ⟶ A) [IsDominant j.left] (f : A ⟶ X)
    (hf : j ≫ f = TauCeti.orbitMap 𝐆 x) (z : 𝟙_ (Over 𝐒) ⟶ A) (g : X ⟶ Y)
    (hg : ModObj.smul (M := 𝐆) (X := X) ≫ g = snd 𝐆 X ≫ g) :
    z ≫ f ≫ g = x ≫ g := by
  have horb : TauCeti.orbitMap 𝐆 x ≫ g = toUnit 𝐆 ≫ x ≫ g := by
    have h1 : TauCeti.orbitMap 𝐆 x =
        lift (𝟙 𝐆) (toUnit 𝐆 ≫ x) ≫ ModObj.smul (M := 𝐆) (X := X) := by
      conv_lhs => rw [← Category.id_comp (TauCeti.orbitMap 𝐆 x), TauCeti.comp_orbitMap]
      rfl
    rw [h1, Category.assoc, hg, lift_snd_assoc, Category.assoc]
  have h2 : f ≫ g = toUnit A ≫ x ≫ g := by
    apply Over.OverMorphism.ext
    refine ext_of_isDominant_of_isSeparated Y.hom ?_ j.left ?_
    · exact (Over.w (f ≫ g)).trans (Over.w (toUnit A ≫ x ≫ g)).symm
    · have h3 : j ≫ f ≫ g = j ≫ toUnit A ≫ x ≫ g := by
        rw [← Category.assoc, hf, horb, comp_toUnit_assoc]
      exact congrArg Over.Hom.left h3
  rw [h2, ← Category.assoc, toUnit_unique (z ≫ toUnit A) (𝟙 _), Category.id_comp]

private theorem appLE_congr_hom {Y Z : Scheme} {f g : Y ⟶ Z} (h : f = g) {U : Z.Opens}
    {W : Y.Opens} (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appLE U W hf s = g.appLE U W hg s := by
  subst h
  rfl

/-- Let `x` be a point of `V`, let `x(t)` be its orbit extended over a curve `A`, and let `y` be
its value at a point `z` of `A`. If `i : V → P` is equivariant, `r` is a function on an open `O`
of `P` fixed by all translations, and `y` maps into `O`, then `x` maps into `O` and `r` vanishes
at `x` exactly when it vanishes at `y`. -/
@[blueprint "HodgeAtoms.orbitLimit_mem_basicOpen_iff"]
theorem orbitLimit_mem_basicOpen_iff {V P : Scheme} (v : V ⟶ 𝐒) (p : P ⟶ 𝐒)
    [LocallyOfFiniteType v] [IsReduced V] [ModObj 𝐆 (Over.mk v)] [ModObj 𝐆 (Over.mk p)]
    (i : Over.mk v ⟶ Over.mk p) [IsModHom 𝐆 i] (x : 𝟙_ (Over 𝐒) ⟶ Over.mk v)
    (A : Over 𝐒) [IsReduced A.left] [IrreducibleSpace A.left]
    (j : 𝐆 ⟶ A) [IsOpenImmersion j.left] (hj : DenseRange j.left) (f : A ⟶ Over.mk v)
    (hf : j ≫ f = TauCeti.orbitMap 𝐆 x) (z : 𝟙_ (Over 𝐒) ⟶ A)
    {O : P.Opens} (r : Γ(P, O))
    (hO : ∀ u : Kˣ, O ≤ (translation p u).hom.left ⁻¹ᵁ O)
    (hr : ∀ u : Kˣ, (translation p u).hom.left.appLE O O (hO u) r = r)
    (hy : (z ≫ f ≫ i).left cp ∈ O) :
    (x ≫ i).left cp ∈ O ∧
      ((x ≫ i).left cp ∈ P.basicOpen r ↔ (z ≫ f ≫ i).left cp ∈ P.basicOpen r) := by
  -- Translations of `V` and of `P` agree through `i`.
  have htr : ∀ u : Kˣ, (translation v u).hom ≫ i = i ≫ (translation p u).hom := by
    intro u
    rw [translation_eq, translation_eq]
    exact TauCeti.translation_hom_comp _ i
  have htrl : ∀ u : Kˣ, (translation v u).hom.left ≫ i.left =
      i.left ≫ (translation p u).hom.left := fun u => congrArg Over.Hom.left (htr u)
  -- Some point of the orbit lies over `O`.
  have hfin : LocallyOfFiniteType (𝐆).hom :=
    TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
  have hJ : JacobsonSpace (𝐆).left := LocallyOfFiniteType.jacobsonSpace (𝐆).hom
  have hWne : ((f.left ⁻¹ᵁ (i.left ⁻¹ᵁ O) : A.left.Opens) : Set A.left).Nonempty :=
    ⟨z.left cp, hy⟩
  have hGne : (Set.range j.left).Nonempty :=
    ⟨j.left ((1 : 𝟙_ (Over 𝐒) ⟶ 𝐆).left cp), _, rfl⟩
  have hgne : (j.left ⁻¹' ((f.left ⁻¹ᵁ (i.left ⁻¹ᵁ O) : A.left.Opens) : Set A.left)).Nonempty := by
    obtain ⟨a, ha1, ha2⟩ := nonempty_preirreducible_inter
      (f.left ⁻¹ᵁ (i.left ⁻¹ᵁ O)).isOpen j.left.isOpenEmbedding.isOpen_range hWne hGne
    obtain ⟨g, rfl⟩ := ha2
    exact ⟨g, ha1⟩
  have hxO : (x ≫ i).left cp ∈ O := by
    obtain ⟨g, hg, hgc⟩ := nonempty_inter_closedPoints hgne
      ((f.left ⁻¹ᵁ (i.left ⁻¹ᵁ O)).isOpen.preimage j.left.continuous).isLocallyClosed
    let q : 𝟙_ (Over 𝐒) ⟶ 𝐆 := (closedPointEquiv (𝐆).hom).symm ⟨g, hgc⟩
    have hq : q.left cp = g := by
      have h := closedPointEquiv_val (𝐆).hom q
      rw [show closedPointEquiv (𝐆).hom q = ⟨g, hgc⟩ from Equiv.apply_symm_apply _ _] at h
      exact h.symm
    set u : Kˣ := pointsEquiv q with hu
    have hqu : q = pointsEquiv.symm u := (pointsEquiv.symm_apply_apply q).symm
    have horb : q ≫ j ≫ f = x ≫ (translation v u).hom := by
      rw [hf, TauCeti.comp_orbitMap, translation_eq, TauCeti.comp_translation_hom, ← hqu,
        toUnit_unit, Category.id_comp, Category.id_comp]
    have hmem : (q ≫ j ≫ f ≫ i).left cp ∈ O := by
      change i.left (f.left (j.left (q.left cp))) ∈ O
      rw [hq]
      exact hg
    have hmem' : ((x ≫ i) ≫ (translation p u).hom).left cp ∈ O := by
      have h : q ≫ j ≫ f ≫ i = (x ≫ i) ≫ (translation p u).hom := by
        rw [← Category.assoc j f i, ← Category.assoc, ← Category.assoc,
          show (q ≫ j) ≫ f = q ≫ j ≫ f from Category.assoc _ _ _, horb, Category.assoc,
          Category.assoc, htr]
      rwa [h] at hmem
    have hback : ((x ≫ i) ≫ (translation p u).hom) ≫ (translation p u⁻¹).hom = x ≫ i := by
      rw [translation_eq, translation_eq, TauCeti.comp_translation_hom,
        TauCeti.comp_translation_hom, toUnit_unit, Category.id_comp, Category.id_comp,
        map_inv, inv_smul_smul]
    have h := hO u⁻¹ hmem'
    change (((x ≫ i) ≫ (translation p u).hom) ≫ (translation p u⁻¹).hom).left cp ∈ O at h
    rwa [hback] at h
  refine ⟨hxO, ?_⟩
  -- The pullback `r'` of `r` to `V` is an invariant function.
  set O' : V.Opens := i.left ⁻¹ᵁ O with hO'def
  obtain ⟨r', hr'def⟩ : ∃ r' : Γ(V, O'), r' = i.left.app O r := ⟨_, rfl⟩
  have hO' : ∀ u : Kˣ, O' ≤ (translation v u).hom.left ⁻¹ᵁ O' := by
    intro u w hw
    have h : i.left ((translation v u).hom.left w) =
        (translation p u).hom.left (i.left w) := by
      have := congrArg (fun m : V ⟶ P => m w) (htrl u)
      simpa only [Scheme.Hom.comp_apply] using this
    change i.left ((translation v u).hom.left w) ∈ O
    rw [h]
    exact hO u hw
  have hr' : ∀ u : Kˣ, (translation v u).hom.left.appLE O' O' (hO' u) r' = r' := by
    intro u
    have happ : r' = i.left.appLE O O' le_rfl r := by
      rw [hr'def, Scheme.Hom.app_eq_appLE]
    have h1 : O' ≤ ((translation v u).hom.left ≫ i.left) ⁻¹ᵁ O := hO' u
    have h2 : O' ≤ (i.left ≫ (translation p u).hom.left) ⁻¹ᵁ O := by
      rw [← htrl u]
      exact h1
    rw [happ, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE,
      appLE_congr_hom (htrl u) _ h2, ← Scheme.Hom.appLE_comp_appLE i.left
        (translation p u).hom.left O O O' (hO u) le_rfl, ConcreteCategory.comp_apply, hr u]
  have hinv := (sectionsAgree_iff _ _ _).mp (sectionsAgree_of_translation v r' hO' hr')
  -- Pull the invariance back along the orbit of `x`.
  have hx' : x.left cp ∈ O' := hxO
  have htop : (⊤ : (𝟙_ (Over 𝐒)).left.Opens) ≤ x.left ⁻¹ᵁ O' := by
    intro s _
    have hs : s = cp := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hs]
    exact hx'
  set W : A.left.Opens := f.left ⁻¹ᵁ O' with hWdef
  set Wg : (𝐆).left.Opens := j.left ⁻¹ᵁ W with hWgdef
  have hconst : W ≤ (toUnit A ≫ x).left ⁻¹ᵁ O' := by
    intro a _
    exact htop (x := (toUnit A).left a) trivial
  have hbar : f.left.appLE O' W le_rfl r' = (toUnit A ≫ x).left.appLE O' W hconst r' := by
    have hred : j.left.appLE W Wg le_rfl (f.left.appLE O' W le_rfl r') =
        j.left.appLE W Wg le_rfl ((toUnit A ≫ x).left.appLE O' W hconst r') := by
      set q : (𝐆).left ⟶ (𝐆 ⊗ Over.mk v).left := (lift (𝟙 𝐆) (toUnit 𝐆 ≫ x)).left with hqdef
      have hqa : q ≫ (ModObj.smul (M := 𝐆) (X := Over.mk v)).left = j.left ≫ f.left := by
        have h : lift (𝟙 𝐆) (toUnit 𝐆 ≫ x) ≫ ModObj.smul (M := 𝐆) (X := Over.mk v) = j ≫ f := by
          rw [hf]
          conv_rhs => rw [← Category.id_comp (TauCeti.orbitMap 𝐆 x), TauCeti.comp_orbitMap]
          rfl
        exact congrArg Over.Hom.left h
      have hqb : q ≫ (snd 𝐆 (Over.mk v)).left = j.left ≫ (toUnit A ≫ x).left := by
        have h : lift (𝟙 𝐆) (toUnit 𝐆 ≫ x) ≫ snd 𝐆 (Over.mk v) = j ≫ toUnit A ≫ x := by
          rw [lift_snd, comp_toUnit_assoc]
        exact congrArg Over.Hom.left h
      set Wp : (𝐆 ⊗ Over.mk v).left.Opens :=
        (ModObj.smul (M := 𝐆) (X := Over.mk v)).left ⁻¹ᵁ O' ⊓ (snd 𝐆 (Over.mk v)).left ⁻¹ᵁ O'
      have hq : Wg ≤ q ⁻¹ᵁ Wp := by
        intro g hg
        refine ⟨?_, ?_⟩
        · change (q ≫ (ModObj.smul (M := 𝐆) (X := Over.mk v)).left) g ∈ O'
          rw [hqa]
          exact hg
        · change (q ≫ (snd 𝐆 (Over.mk v)).left) g ∈ O'
          rw [hqb]
          exact hconst (x := j.left g) hg
      have h := congrArg (q.appLE Wp Wg hq) (hinv Wp inf_le_left inf_le_right)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE] at h
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
        appLE_congr_hom hqa.symm _ (by rw [hqa]; exact le_rfl),
        appLE_congr_hom hqb.symm _ (by
          rw [hqb]
          exact fun g hg => hconst (x := j.left g) hg)]
      exact h
    rw [← sub_eq_zero, ← basicOpen_eq_bot_iff]
    set d := f.left.appLE O' W le_rfl r' - (toUnit A ≫ x).left.appLE O' W hconst r' with hd
    have hjd : j.left.appLE W Wg le_rfl d = 0 := by
      rw [hd, map_sub, hred, sub_self]
    by_contra hne
    have hn : ((A.left.basicOpen d : A.left.Opens) : Set A.left).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      exact fun h0 => hne (TopologicalSpace.Opens.ext h0)
    obtain ⟨g, hg⟩ := hj.exists_mem_open (A.left.basicOpen d).isOpen hn
    have h1 : g ∈ (𝐆).left.basicOpen (j.left.appLE W Wg le_rfl d) := by
      rw [Scheme.basicOpen_appLE]
      exact ⟨A.left.basicOpen_le d hg, hg⟩
    rw [hjd, Scheme.basicOpen_zero] at h1
    exact h1
  -- Evaluate at `z`.
  have hzW : (⊤ : (𝟙_ (Over 𝐒)).left.Opens) ≤ z.left ⁻¹ᵁ W := by
    intro s _
    have hs : s = cp := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hs]
    exact hy
  have hval : (z.left ≫ f.left).appLE O' ⊤ hzW r' = x.left.appLE O' ⊤ htop r' := by
    have h := congrArg (z.left.appLE W ⊤ hzW) hbar
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE] at h
    have hzx : z.left ≫ (toUnit A ≫ x).left = x.left := by
      have h' : z ≫ toUnit A ≫ x = x := by
        rw [← Category.assoc, toUnit_unique (z ≫ toUnit A) (𝟙 _), Category.id_comp]
      exact congrArg Over.Hom.left h'
    rwa [appLE_congr_hom hzx _ htop] at h
  have hb1 := Scheme.basicOpen_appLE (z.left ≫ f.left) ⊤ O' hzW r'
  have hb2 := Scheme.basicOpen_appLE x.left ⊤ O' htop r'
  rw [hval] at hb1
  have h3 := hb2.symm.trans hb1
  rw [top_inf_eq, top_inf_eq] at h3
  have h4 : (Over.mk v).left.basicOpen r' = i.left ⁻¹ᵁ P.basicOpen r := by
    rw [hr'def]
    exact (Scheme.preimage_basicOpen i.left r).symm
  have h5 := congrArg (fun U : (𝟙_ (Over 𝐒)).left.Opens =>
    (cp : (𝟙_ (Over 𝐒)).left) ∈ U) h3
  rw [h4] at h5
  exact Iff.of_eq h5

end HodgeAtoms
