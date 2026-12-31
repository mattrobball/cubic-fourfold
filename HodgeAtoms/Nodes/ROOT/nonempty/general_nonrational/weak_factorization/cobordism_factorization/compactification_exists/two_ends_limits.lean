module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.end_universal_property

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- The image of an equivariant open immersion is stable under the action: a point whose translate
lies in the image already lies in the image. -/
theorem smul_preimage_opensRange_le {G L Z : Over 𝐒} [GrpObj G] [ModObj G L] [ModObj G Z]
    (k : L ⟶ Z) [IsModHom G k] [IsOpenImmersion k.left] :
    (ModObj.smul (M := G) (X := Z)).left ⁻¹ᵁ k.left.opensRange ≤
      (snd G Z).left ⁻¹ᵁ k.left.opensRange := by
  intro w hw
  let T : Over 𝐒 := Over.mk ((G ⊗ Z).left.fromSpecResidueField w ≫ (G ⊗ Z).hom)
  let t : T ⟶ G ⊗ Z := Over.homMk ((G ⊗ Z).left.fromSpecResidueField w) rfl
  have htw : ∀ a : T.left, t.left a = w := fun a => by
    have h : t.left a ∈ Set.range ((G ⊗ Z).left.fromSpecResidueField w) := ⟨a, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at h
  have hrange : Set.range (t ≫ ModObj.smul (M := G) (X := Z)).left ⊆ Set.range k.left := by
    rintro _ ⟨a, rfl⟩
    change (ModObj.smul (M := G) (X := Z)).left (t.left a) ∈ Set.range k.left
    rw [htw a]
    exact hw
  let yl : T.left ⟶ L.left := IsOpenImmersion.lift k.left _ hrange
  have hyl : yl ≫ k.left = (t ≫ ModObj.smul (M := G) (X := Z)).left :=
    IsOpenImmersion.lift_fac _ _ _
  let y : T ⟶ L := Over.homMk yl (by
    rw [← Over.w k, ← Category.assoc, hyl]
    exact Over.w _)
  have hy : y ≫ k = t ≫ ModObj.smul (M := G) (X := Z) := by
    ext1
    exact hyl
  let g : T ⟶ G := t ≫ fst G Z
  let z : T ⟶ Z := t ≫ snd G Z
  have ht : lift g z = t := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
    · rw [lift_snd]
  have hz : z = (lift (g ≫ GrpObj.inv) y ≫ ModObj.smul (M := G) (X := L)) ≫ k := by
    have h1 : γ[G, L] ≫ k = (G ◁ k) ≫ γ[G, Z] := IsModHom.smul_hom
    have hμ : lift (g ≫ GrpObj.inv) g ≫ MonObj.mul = toUnit T ≫ MonObj.one := by
      have h : lift (g ≫ GrpObj.inv) g = g ≫ lift GrpObj.inv (𝟙 G) := by
        rw [comp_lift, Category.comp_id]
      rw [h, Category.assoc, GrpObj.left_inv, ← Category.assoc, comp_toUnit]
    have h2 : (G ◁ γ[G, Z]) ≫ γ[G, Z] =
        (α_ G G Z).inv ≫ (MonObj.mul ▷ Z) ≫ γ[G, Z] := by
      have h : (MonObj.mul ▷ Z) ≫ γ[G, Z] = (α_ G G Z).hom ≫ (G ◁ γ[G, Z]) ≫ γ[G, Z] :=
        ModObj.mul_smul (M := G) (X := Z)
      rw [h, Iso.inv_hom_id_assoc]
    have h4 : (MonObj.one ▷ Z) ≫ γ[G, Z] = (λ_ Z).hom := ModObj.one_smul (M := G) (X := Z)
    have h3 : lift (g ≫ GrpObj.inv) (lift g z ≫ γ[G, Z]) ≫ γ[G, Z] = z := by
      rw [← lift_whiskerLeft, Category.assoc, h2, lift_lift_associator_inv_assoc,
        lift_whiskerRight_assoc, hμ, ← lift_whiskerRight_assoc, h4]
      exact lift_leftUnitor_hom (toUnit T) z
    rw [Category.assoc, h1, lift_whiskerLeft_assoc, hy]
    rw [ht] at h3
    exact h3.symm
  have a : T.left := IsLocalRing.closedPoint ((G ⊗ Z).left.residueField w)
  refine ⟨(lift (g ≫ GrpObj.inv) y ≫ ModObj.smul (M := G) (X := L)).left a, ?_⟩
  have h := congrArg (fun q : T ⟶ Z => q.left a) hz
  change (snd G Z).left (t.left a) = k.left _ at h
  rw [htw a] at h
  exact h.symm

/-- A contraction of an invariant open piece `L` onto a fixed subscheme extends the orbit map on
the piece, over the affine-line chart, and characterizes the morphisms into the piece. -/
theorem exists_end_chart {Z X L : Over 𝐒} [ModObj 𝐆 Z] [ModObj 𝐆 L] (k : L ⟶ Z) [IsModHom 𝐆 k]
    [IsOpenImmersion k.left] (p : L ⟶ X) (s : X ⟶ L) (e : X ⟶ Z) (he : s ≫ k = e)
    (j : 𝐆 ⟶ 𝐀) (hj : DenseRange j.left) (z : 𝟙_ (Over 𝐒) ⟶ 𝐀) (c : 𝐀 ⊗ L ⟶ L)
    (hc : j ▷ L ≫ c = γ[𝐆, L]) (h0 : ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s) :
    ∃ (c' : 𝐀 ⊗ Over.mk (k.left.opensRange.ι ≫ Z.hom) ⟶ Z)
      (l : Over.mk (k.left.opensRange.ι ≫ Z.hom) ⟶ X),
      j ▷ Over.mk (k.left.opensRange.ι ≫ Z.hom) ≫ c' =
        𝐆 ◁ (Over.homMk k.left.opensRange.ι rfl : Over.mk (k.left.opensRange.ι ≫ Z.hom) ⟶ Z) ≫
          ModObj.smul (M := 𝐆) (X := Z) ∧
      ((λ_ (Over.mk (k.left.opensRange.ι ≫ Z.hom))).inv ≫
          z ▷ Over.mk (k.left.opensRange.ι ≫ Z.hom)) ≫ c' = l ≫ e ∧
      (∀ (T : Over 𝐒) (f : T ⟶ Z), Set.range f.left ⊆ Set.range k.left.opensRange.ι ↔
        ∃ (F : 𝐀 ⊗ T ⟶ Z) (g : T ⟶ X),
          j ▷ T ≫ F = 𝐆 ◁ f ≫ ModObj.smul (M := 𝐆) (X := Z) ∧
          ((λ_ T).inv ≫ z ▷ T) ≫ F = g ≫ e) ∧
      ∀ {T : Scheme} (a : T ⟶ k.left.opensRange.toScheme) (b : T ⟶ L.left),
        b ≫ k.left = a ≫ k.left.opensRange.ι → a ≫ l.left = b ≫ p.left := by
  have hmrange : Set.range k.left.opensRange.ι ⊆ Set.range k.left := by
    rw [Scheme.Opens.range_ι]
    exact subset_rfl
  let ml : k.left.opensRange.toScheme ⟶ L.left :=
    IsOpenImmersion.lift k.left k.left.opensRange.ι hmrange
  have hml : ml ≫ k.left = k.left.opensRange.ι := IsOpenImmersion.lift_fac _ _ _
  let m : Over.mk (k.left.opensRange.ι ≫ Z.hom) ⟶ L := Over.homMk ml (by
    change ml ≫ L.hom = k.left.opensRange.ι ≫ Z.hom
    rw [← Over.w k, ← Category.assoc, hml])
  have hm : m ≫ k = (Over.homMk k.left.opensRange.ι rfl :
      Over.mk (k.left.opensRange.ι ≫ Z.hom) ⟶ Z) := by
    ext1
    exact hml
  have hk : γ[𝐆, L] ≫ k = (𝐆 ◁ k) ≫ γ[𝐆, Z] := IsModHom.smul_hom
  have hfac : j ▷ Over.mk (k.left.opensRange.ι ≫ Z.hom) ≫ (𝐀 ◁ m ≫ c ≫ k) =
      𝐆 ◁ (Over.homMk k.left.opensRange.ι rfl : Over.mk (k.left.opensRange.ι ≫ Z.hom) ⟶ Z) ≫
        ModObj.smul (M := 𝐆) (X := Z) := by
    rw [← whisker_exchange_assoc, reassoc_of% hc, hk, ← MonoidalCategory.whiskerLeft_comp_assoc, hm]
  have hlim : ((λ_ (Over.mk (k.left.opensRange.ι ≫ Z.hom))).inv ≫
        z ▷ Over.mk (k.left.opensRange.ι ≫ Z.hom)) ≫ (𝐀 ◁ m ≫ c ≫ k) = (m ≫ p) ≫ e := by
    have h1 : ((λ_ (Over.mk (k.left.opensRange.ι ≫ Z.hom))).inv ≫
          z ▷ Over.mk (k.left.opensRange.ι ≫ Z.hom)) ≫ 𝐀 ◁ m =
        m ≫ (λ_ L).inv ≫ z ▷ L := by
      rw [Category.assoc, ← whisker_exchange, ← Category.assoc,
        ← leftUnitor_inv_naturality, Category.assoc]
    rw [← Category.assoc, h1, ← he]
    simp only [Category.assoc]
    rw [← Category.assoc (z ▷ L), ← Category.assoc (λ_ L).inv, ← Category.assoc (λ_ L).inv, h0]
    simp only [Category.assoc]
  refine ⟨𝐀 ◁ m ≫ c ≫ k, m ≫ p, hfac, hlim, fun T f => ?_, fun a b hab => ?_⟩
  · have he' : Set.range e.left ⊆ (k.left.opensRange : Set Z.left) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨s.left x, congrArg (fun q : X ⟶ Z => q.left x) he⟩
    exact range_subset_iff_exists_extension e k.left.opensRange (smul_preimage_opensRange_le k)
      he' j hj z _ (m ≫ p) hfac hlim f
  · have h : a ≫ ml = b := by
      rw [← cancel_mono k.left, Category.assoc, hml, hab]
    change a ≫ ml ≫ p.left = b ≫ p.left
    rw [← Category.assoc, h]

/-- The orbit of a closed point of `V` that lands in a contracted piece of a compactification
extends over the affine-line chart, with value at zero on the fixed subscheme. -/
theorem exists_orbit_extension_to_end {V : Scheme} (v : V ⟶ 𝐒) [LocallyOfFiniteType v]
    [ModObj 𝐆 (Over.mk v)] {Z X L : Over 𝐒} [ModObj 𝐆 Z] [ModObj 𝐆 L] (i : Over.mk v ⟶ Z)
    [IsModHom 𝐆 i] (k : L ⟶ Z) [IsModHom 𝐆 k] [IsOpenImmersion k.left] (p : L ⟶ X) (s : X ⟶ L)
    (j : 𝐆 ⟶ 𝐀) (z : 𝟙_ (Over 𝐒) ⟶ 𝐀) (c : 𝐀 ⊗ L ⟶ L) (hc : j ▷ L ≫ c = γ[𝐆, L])
    (h0 : ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s) (x : closedPoints V)
    (hx : i.left x.val ∈ Set.range k.left) :
    ∃ (ζ : 𝟙_ (Over 𝐒) ⟶ L) (f : 𝐀 ⟶ Z),
      (ζ ≫ k).left (IsLocalRing.closedPoint ℂ) = i.left x.val ∧
      j ≫ f = orbit v x ≫ i ∧ z ≫ f = ζ ≫ p ≫ s ≫ k := by
  let ξ : 𝟙_ (Over 𝐒) ⟶ Over.mk v := (closedPointEquiv v).symm x
  have hξx : ξ.left (IsLocalRing.closedPoint ℂ) = x.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have hrange : Set.range (ξ ≫ i).left ⊆ Set.range k.left := by
    rintro _ ⟨t, rfl⟩
    have ht : t = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change i.left (ξ.left t) ∈ Set.range k.left
    rw [ht, hξx]
    exact hx
  let ζl : (𝟙_ (Over 𝐒)).left ⟶ L.left := IsOpenImmersion.lift k.left (ξ ≫ i).left hrange
  have hζl : ζl ≫ k.left = (ξ ≫ i).left := IsOpenImmersion.lift_fac _ _ _
  let ζ : 𝟙_ (Over 𝐒) ⟶ L := Over.homMk ζl (by
    rw [← Over.w k, ← Category.assoc, hζl]
    exact Over.w (ξ ≫ i))
  have hζ : ζ ≫ k = ξ ≫ i := by
    ext1
    exact hζl
  have hk : γ[𝐆, L] ≫ k = (𝐆 ◁ k) ≫ γ[𝐆, Z] := IsModHom.smul_hom
  have hi : γ[𝐆, Over.mk v] ≫ i = (𝐆 ◁ i) ≫ γ[𝐆, Z] := IsModHom.smul_hom
  refine ⟨ζ, lift (𝟙 𝐀) (toUnit 𝐀 ≫ ζ) ≫ c ≫ k, ?_, ?_, ?_⟩
  · rw [hζ]
    exact congrArg i.left hξx
  · have h1 : j ≫ lift (𝟙 𝐀) (toUnit 𝐀 ≫ ζ) ≫ c ≫ k =
        lift (𝟙 𝐆) (toUnit 𝐆 ≫ ζ) ≫ (j ▷ L) ≫ c ≫ k := by
      rw [← Category.assoc, comp_lift, lift_whiskerRight_assoc, Category.comp_id,
        Category.id_comp, ← Category.assoc j (toUnit 𝐀), comp_toUnit]
    have h2 : orbit v x = lift (𝟙 𝐆) (toUnit 𝐆 ≫ ξ) ≫ γ[𝐆, Over.mk v] := by
      rw [orbit_def, ← Category.id_comp (TauCeti.orbitMap 𝐆 _), TauCeti.comp_orbitMap,
        Hom.smul_def]
    rw [h1, h2, ← Category.assoc (j ▷ L), hc, hk, lift_whiskerLeft_assoc]
    simp only [Category.assoc, hζ, hi, lift_whiskerLeft_assoc]
  · have h1 : z ≫ lift (𝟙 𝐀) (toUnit 𝐀 ≫ ζ) = ζ ≫ (λ_ L).inv ≫ z ▷ L := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, Category.assoc,
          whiskerRight_fst, leftUnitor_inv_fst_assoc, ← Category.assoc,
          toUnit_unique (ζ ≫ toUnit L) (𝟙 _), Category.id_comp]
      · rw [Category.assoc, lift_snd, Category.assoc, Category.assoc, whiskerRight_snd,
          leftUnitor_inv_snd, Category.comp_id, ← Category.assoc,
          toUnit_unique (z ≫ toUnit 𝐀) (𝟙 _), Category.id_comp]
    have h0' : (λ_ L).inv ≫ z ▷ L ≫ c = p ≫ s := by rw [← Category.assoc]; exact h0
    rw [← Category.assoc, h1]
    simp only [Category.assoc]
    rw [reassoc_of% h0']

end HodgeAtoms
