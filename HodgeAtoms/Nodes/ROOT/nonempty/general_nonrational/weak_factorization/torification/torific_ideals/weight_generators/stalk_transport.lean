module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits.proper_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal.api
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit

/-!
# Local character ideals on an equivariant open subscheme

The local character ideal of a closed point, the closedness of its orbit and the translation of an
equivariant ideal sheaf, compared on a scheme with action and on an equivariant open subscheme.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

section Stalks

/-- The stalk map at two equal points. -/
private theorem eqToHom_stalkMap {B V : Scheme} (i : V ⟶ B) {x y : V} (h : x = y) :
    eqToHom (congrArg (fun z => B.presheaf.stalk (i z)) h) ≫ i.stalkMap y =
      i.stalkMap x ≫ eqToHom (congrArg V.presheaf.stalk h) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Stalk maps of equal morphisms. -/
private theorem stalkMap_eq_of_eq {B V : Scheme} {f g : V ⟶ B} (h : f = g) (x : V) :
    f.stalkMap x = eqToHom (congrArg (fun k : V ⟶ B => B.presheaf.stalk (k x)) h) ≫
      g.stalkMap x := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- Rearranging a composite along two commutative squares. -/
private theorem comp_comp_eq_of_eq {C : Type*} [Category* C] {P Q R D E : C} {e : P ⟶ Q}
    {s : Q ⟶ P} {u : P ⟶ D} {e' : Q ⟶ R} {t : R ⟶ E} {a : E ⟶ D} {k : D ⟶ E}
    (h1 : s ≫ u = e' ≫ t ≫ a) (h2 : (e ≫ e') ≫ t = u ≫ k) : (e ≫ s) ≫ u = u ≫ k ≫ a := by
  rw [Category.assoc, h1, ← Category.assoc u, ← h2, Category.assoc, Category.assoc]

/-- A morphism that intertwines endomorphisms `α` and `ψ` fixing a point and its image intertwines
their actions on the stalks. -/
private theorem stalkMap_intertwines {B V : Scheme} (i : V ⟶ B) (α : V ⟶ V) (ψ : B ⟶ B)
    (h : α ≫ i = i ≫ ψ) (x : V) (hα : α x = x) (hψ : ψ (i x) = i x) :
    (eqToHom (congrArg B.presheaf.stalk hψ.symm) ≫ ψ.stalkMap (i x)) ≫ i.stalkMap x =
      i.stalkMap x ≫ eqToHom (congrArg V.presheaf.stalk hα.symm) ≫ α.stalkMap x := by
  have h1 : ψ.stalkMap (i x) ≫ i.stalkMap x =
      eqToHom (congrArg (fun k : V ⟶ B => B.presheaf.stalk (k x)) h.symm) ≫
        i.stalkMap (α x) ≫ α.stalkMap x :=
    (Scheme.Hom.stalkMap_comp i ψ x).symm.trans ((stalkMap_eq_of_eq h.symm x).trans
      (congrArg (CategoryStruct.comp _) (Scheme.Hom.stalkMap_comp α i x)))
  exact comp_comp_eq_of_eq h1 ((congrArg (fun k => k ≫ i.stalkMap (α x)) (eqToHom_trans _ _)).trans
    (eqToHom_stalkMap i hα.symm))

/-- Under an open immersion that intertwines endomorphisms fixing a point and its image, a germ is
multiplied by a constant if and only if its restriction is. -/
private theorem semiInvariant_germ_iff {B V S : Scheme} (i : V ⟶ B) [IsOpenImmersion i]
    (b : B ⟶ S) (α : V ⟶ V) (ψ : B ⟶ B) (h : α ≫ i = i ≫ ψ) (x : V) (hα : α x = x)
    (hψ : ψ (i x) = i x) (k : S.presheaf.stalk (b (i x))) (g : B.presheaf.stalk (i x)) :
    (eqToHom (congrArg B.presheaf.stalk hψ.symm) ≫ ψ.stalkMap (i x)) g =
        b.stalkMap (i x) k * g ↔
      (eqToHom (congrArg V.presheaf.stalk hα.symm) ≫ α.stalkMap x) (i.stalkMap x g) =
        (i ≫ b).stalkMap x k * i.stalkMap x g := by
  have h1 : i.stalkMap x ((eqToHom (congrArg B.presheaf.stalk hψ.symm) ≫ ψ.stalkMap (i x)) g) =
      (eqToHom (congrArg V.presheaf.stalk hα.symm) ≫ α.stalkMap x) (i.stalkMap x g) :=
    ConcreteCategory.congr_hom (stalkMap_intertwines i α ψ h x hα hψ) g
  have h2 : (i ≫ b).stalkMap x k = i.stalkMap x (b.stalkMap (i x) k) :=
    ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp i b x) k
  rw [← h1, h2, ← map_mul]
  exact (ConcreteCategory.bijective_of_isIso (i.stalkMap x)).injective.eq_iff.symm

end Stalks

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

variable {B : Scheme} (b : B ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType b]
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]

omit [IsAlgClosed K] [LocallyOfFiniteType b] in
/-- An equivariant ideal sheaf is its own inverse image under every translation. -/
theorem comap_translation_eq {J : B.IdealSheafData}
    (hJ : J.comap (γ[𝐆, Over.mk b]).left = J.comap (snd 𝐆 (Over.mk b)).left) (u : Kˣ) :
    J.comap (translation b u).hom.left = J := by
  let g := (pointsEquiv (R := K)).symm u
  let s : Over.mk b ⟶ 𝐆 ⊗ Over.mk b := lift (toUnit _ ≫ g) (𝟙 _)
  have h1 : s ≫ γ[𝐆, Over.mk b] = (translation b u).hom := by
    have h := TauCeti.comp_translation_hom (𝟙 (Over.mk b)) g
    rw [Category.id_comp] at h
    rw [translation_eq, h, Hom.smul_def]
  have h2 : s ≫ snd 𝐆 (Over.mk b) = 𝟙 (Over.mk b) := lift_snd _ _
  rw [← h1, Over.comp_left, Scheme.IdealSheafData.comap_comp, hJ,
    ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, h2, Over.id_left,
    Scheme.IdealSheafData.comap_id]

/-- A closed point with closed orbit does not lie in an orbit that is not closed. -/
theorem notMem_iUnion_nonclosed_orbits {y : closedPoints B}
    (hy : IsClosed (Set.range (orbit b y).left)) :
    y.val ∉ ⋃ (q : closedPoints B) (_ : ¬ IsClosed (Set.range (orbit b q).left)),
      Set.range (orbit b q).left := by
  intro hmem
  obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hmem
  refine hq ?_
  have h1 : LocallyOfFiniteType 𝐆.hom :=
    TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
  have h2 : ((closedPointEquiv b).symm y).left (IsLocalRing.closedPoint K) = y.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have h3 : ((closedPointEquiv b).symm y).left (IsLocalRing.closedPoint K) ∈
      TauCeti.SchemeAction.orbit 𝐆 ((closedPointEquiv b).symm q) := by
    rw [h2, TauCeti.SchemeAction.orbit_def, ← orbit_def]
    exact hyq
  obtain ⟨g, hg⟩ := (TauCeti.SchemeAction.left_apply_mem_orbit_iff 𝐆 _ _ _).1 h3
  rw [orbit_def, ← TauCeti.SchemeAction.orbit_def, ← TauCeti.SchemeAction.orbit_smul 𝐆 g, hg,
    TauCeti.SchemeAction.orbit_def, ← orbit_def]
  exact hy

variable {V : Scheme} (i : V ⟶ B) [IsOpenImmersion i]
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk (i ≫ b))]

omit [IsAlgClosed K] [LocallyOfFiniteType b] [IsOpenImmersion i] in
/-- An equivariant morphism intertwines translations. -/
theorem translation_comp_left
    (hi : IsModHom 𝐆 (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)) (u : Kˣ) :
    (translation (i ≫ b) u).hom.left ≫ i = i ≫ (translation b u).hom.left := by
  have h1 : (translation (i ≫ b) u).hom ≫ (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b) =
      Over.homMk i rfl ≫ (translation b u).hom := by
    rw [translation_eq, translation_eq]
    exact TauCeti.translation_hom_comp _ _
  exact congrArg Over.Hom.left h1

/-- The local character ideals of a closed point of an equivariant open subscheme are the
restrictions of those of its image. -/
theorem torificStalkCharacterIdeal_map_stalkMap
    (hi : IsModHom 𝐆 (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)) (x : closedPoints V)
    (hx : i x.val ∈ closedPoints B) (c : ℤ) :
    (torificStalkCharacterIdeal b ⟨i x.val, hx⟩ c).map (i.stalkMap x.val).hom =
      torificStalkCharacterIdeal (i ≫ b) x c := by
  let := action b
  let := action (i ≫ b)
  let y : closedPoints B := ⟨i x.val, hx⟩
  have hsmul : ∀ t : Kˣ, i (t • x).val = (t • y).val := fun t =>
    left_smul_closedPoint (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b) (y := y) rfl t
  have hstab : ∀ t : Kˣ, t ∈ MulAction.stabilizer Kˣ x ↔ t ∈ MulAction.stabilizer Kˣ y := by
    intro t
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
    constructor
    · intro h
      apply Subtype.ext
      rw [← hsmul, h]
    · intro h
      apply Subtype.ext
      apply i.isOpenEmbedding.injective
      rw [hsmul, h]
  rw [torificStalkCharacterIdeal_eq_span, torificStalkCharacterIdeal_eq_span, Ideal.map_span]
  congr 1
  ext f
  have hα : ∀ t : Kˣ, t ∈ MulAction.stabilizer Kˣ x →
      (translation (i ≫ b) t).hom.left x.val = x.val := fun t ht =>
    (translation_apply (i ≫ b) t x).symm.trans (congrArg Subtype.val ht)
  have hψ : ∀ t : Kˣ, t ∈ MulAction.stabilizer Kˣ y →
      (translation b t).hom.left (i x.val) = i x.val := fun t ht =>
    (translation_apply b t y).symm.trans (congrArg Subtype.val ht)
  constructor
  · rintro ⟨g, hg, rfl⟩ t ht
    exact (semiInvariant_germ_iff i b _ _ (translation_comp_left b i hi t) x.val (hα t ht)
      (hψ t ((hstab t).1 ht)) _ g).1 (hg t ((hstab t).1 ht))
  · intro hf
    obtain ⟨g, rfl⟩ := (ConcreteCategory.bijective_of_isIso (i.stalkMap x.val)).2 f
    exact ⟨g, fun t ht => (semiInvariant_germ_iff i b _ _ (translation_comp_left b i hi t) x.val
      (hα t ((hstab t).2 ht)) (hψ t ht) _ g).2 (hf t ((hstab t).2 ht)), rfl⟩

/-- Let `p` be an invariant morphism from `B` and `V` an equivariant open subscheme which is the
preimage of a set in the target. If the orbit in `V` of a closed point is closed, then so is its
orbit in `B`. -/
theorem isClosed_orbit_of_preimage (Q : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType Q.hom]
    (p : Over.mk b ⟶ Q) (hp : γ[𝐆, Over.mk b] ≫ p = snd 𝐆 (Over.mk b) ≫ p)
    (hi : IsModHom 𝐆 (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)) (T : Set Q.left)
    (hT : Set.range i = p.left ⁻¹' T) (x : closedPoints V) (y : closedPoints B)
    (hxy : i x.val = y.val) (hx : IsClosed (Set.range (orbit (i ≫ b) x).left)) :
    IsClosed (Set.range (orbit b y).left) := by
  have h1 : orbit (i ≫ b) x ≫ (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b) = orbit b y :=
    orbit_comp_of_isModHom (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b) hxy
  have h2 : Set.range (orbit b y).left = i '' Set.range (orbit (i ≫ b) x).left := by
    rw [← h1, ← Set.range_comp]
    rfl
  -- the orbit lies in one closed fibre of `p`
  obtain ⟨z, hz⟩ := exists_closedPoint_eq (v := Q.hom) p y
  have h3 : ∀ g, p.left ((orbit b y).left g) = p.left y.val := by
    have h4 : orbit b y ≫ p = toUnit 𝐆 ≫ (closedPointEquiv b).symm y ≫ p := by
      rw [orbit_def, ← Category.id_comp (TauCeti.orbitMap _ _), TauCeti.comp_orbitMap,
        Hom.smul_def, Category.assoc, hp, lift_snd_assoc, Category.assoc]
    intro g
    have h0 : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of K)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have h5 : p.left ((orbit b y).left g) =
        p.left (((closedPointEquiv b).symm y).left ((toUnit 𝐆).left g)) :=
      congrArg (fun k : 𝐆.left ⟶ Q.left => k g) (congrArg Over.Hom.left h4)
    rw [h5, Subsingleton.elim ((toUnit 𝐆).left g) (IsLocalRing.closedPoint K),
      ← closedPointEquiv_val, Equiv.apply_symm_apply]
  have h6 : IsClosed (p.left ⁻¹' {p.left y.val}) := by
    refine IsClosed.preimage p.left.continuous ?_
    rw [hz]
    exact z.property
  obtain ⟨C, hC, hCx⟩ := i.isOpenEmbedding.isInducing.isClosed_iff.1 hx
  have h7 : Set.range (orbit b y).left = C ∩ p.left ⁻¹' {p.left y.val} := by
    rw [h2, ← hCx, Set.image_preimage_eq_inter_range]
    apply Set.Subset.antisymm
    · rintro _ ⟨hw, w, rfl⟩
      refine ⟨hw, ?_⟩
      have h8 : i w ∈ Set.range (orbit b y).left := by
        rw [h2, ← hCx]
        exact ⟨w, hw, rfl⟩
      obtain ⟨g, hg⟩ := h8
      rw [← hg]
      exact h3 g
    · rintro w ⟨hw, hw'⟩
      refine ⟨hw, ?_⟩
      have h9 : y.val ∈ p.left ⁻¹' T := hT ▸ ⟨x.val, hxy⟩
      rw [hT, Set.mem_preimage, show p.left w = p.left y.val from hw']
      exact h9
  rw [h7]
  exact hC.inter h6

end HodgeAtoms
