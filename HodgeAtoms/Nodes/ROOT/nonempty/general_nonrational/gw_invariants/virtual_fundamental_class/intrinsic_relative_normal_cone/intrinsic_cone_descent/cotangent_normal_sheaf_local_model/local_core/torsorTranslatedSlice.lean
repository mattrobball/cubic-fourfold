module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.torsorTranslated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms.Stack.CotangentLocal

universe u
variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]

set_option backward.isDefEq.respectTransparency false in
theorem coverTranslated_slice {T E : Over S} (p : E ⟶ T)
    [Flat p.left] [Surjective p.left] [LocallyOfFinitePresentation p.left]
    (y z : (quotientSlice G P).CoGrothendieck)
    (a : T ⟶ y.base) (b : T ⟶ z.base)
    (ha : ∃ e : y.base = T, a ≫ eqToHom e = 𝟙 _)
    (u : E ⟶ y.fiber.E) (v : E ⟶ z.fiber.E)
    (hu : u ≫ y.fiber.π = p ≫ a) (hv : v ≫ z.fiber.π = p ≫ b)
    (he : u ≫ y.fiber.eps = v ≫ z.fiber.eps)
    (hc : ∀ (W : Over S) (w w' : W ⟶ E), w ≫ p = w' ≫ p →
      ∃ c : W ⟶ G, c • (w ≫ u) = w' ≫ u ∧ c • (w ≫ v) = w' ≫ v) :
    ∃! F : y ⟶ z, a ≫ F.base = b ∧ u ≫ normalQuotientCarrierMap F = v := by
  obtain ⟨T', Y⟩ := y
  obtain ⟨e, h⟩ := ha
  change T' = T at e
  subst T'
  simp only [eqToHom_refl, Category.comp_id] at h
  subst a
  simp only [Category.comp_id] at hu
  simp only [Category.id_comp]
  let Z := QuotientStack.pullbackObj b z.fiber
  let r : Z.E ⟶ z.fiber.E := pullback.fst z.fiber.π b
  let v' : E ⟶ Z.E := pullback.lift v p hv
  have vr : v' ≫ r = v := pullback.lift_fst _ _ _
  have vp : v' ≫ Z.π = p := pullback.lift_snd _ _ _
  have hr : IsModHom G r := by
    refine { smul_hom := ?_ }
    change pullbackSMul z.fiber.π b z.fiber.isTorsor.actOver ≫ pullback.fst _ _ = _
    exact pullback.lift_fst _ _ _
  have he' : u ≫ Y.eps = v' ≫ Z.eps := by
    change u ≫ Y.eps = v' ≫ r ≫ z.fiber.eps
    rw [← Category.assoc, vr]
    exact he
  obtain ⟨m, hm, unique⟩ := coverTranslated_hom p Y Z u v' hu vp he' (by
    intro W w w' hw
    obtain ⟨c, hcu, hcv⟩ := hc W w w' hw
    refine ⟨c, hcu, ?_⟩
    apply (IsPullback.of_hasPullback z.fiber.π b).hom_ext
    · change (c • (w ≫ v')) ≫ r = (w' ≫ v') ≫ r
      rw [IsModHom.map_smul, Category.assoc, Category.assoc, vr]
      exact hcv
    · change (c • (w ≫ v')) ≫ Z.π = (w' ≫ v') ≫ Z.π
      rw [Hom.smul_def, Category.assoc, Z.isTorsor.actOver, lift_snd_assoc,
        Category.assoc, Category.assoc, vp, hw])
  refine ⟨⟨b, m⟩, ⟨rfl, ?_⟩, ?_⟩
  · change u ≫ m.u ≫ r = v
    rw [← Category.assoc, hm, vr]
  · rintro ⟨q, n⟩ ⟨hp, hn⟩
    change q = b at hp
    subst q
    let k : Y ⟶ Z := n
    have hk : u ≫ k.u = v' := by
      apply (IsPullback.of_hasPullback z.fiber.π b).hom_ext
      · change (u ≫ k.u) ≫ r = v' ≫ r
        rw [Category.assoc, vr]
        exact hn
      · change (u ≫ k.u) ≫ Z.π = v' ≫ Z.π
        rw [Category.assoc, k.overT, vp]
        exact hu
    exact congrArg (fun j : Y ⟶ Z => (⟨b, j⟩ : (⟨T, Y⟩ : (quotientSlice G P).CoGrothendieck) ⟶ z)) (unique k hk)

set_option backward.isDefEq.respectTransparency false in
theorem torsorTranslated_slice (x y z : (quotientSlice G P).CoGrothendieck)
    (a : x.base ⟶ y.base) (b : x.base ⟶ z.base)
    (ha : ∃ e : y.base = x.base, a ≫ eqToHom e = 𝟙 _)
    (u : x.fiber.E ⟶ y.fiber.E) (v : x.fiber.E ⟶ z.fiber.E)
    (hu : u ≫ y.fiber.π = x.fiber.π ≫ a) (hv : v ≫ z.fiber.π = x.fiber.π ≫ b)
    (he : u ≫ y.fiber.eps = v ≫ z.fiber.eps)
    (hc : ∀ (W : Over S) (w w' : W ⟶ x.fiber.E), w ≫ x.fiber.π = w' ≫ x.fiber.π →
      ∃ c : W ⟶ G, c • (w ≫ u) = w' ≫ u ∧ c • (w ≫ v) = w' ≫ v) :
    ∃! F : y ⟶ z, a ≫ F.base = b ∧ u ≫ normalQuotientCarrierMap F = v := by
  have := x.fiber.isTorsor.isFlat
  have := x.fiber.isTorsor.isSurjective
  have := x.fiber.isTorsor.locallyOfFinitePresentation
  exact coverTranslated_slice x.fiber.π y z a b ha u v hu hv he hc

end HodgeAtoms.Stack.CotangentLocal
