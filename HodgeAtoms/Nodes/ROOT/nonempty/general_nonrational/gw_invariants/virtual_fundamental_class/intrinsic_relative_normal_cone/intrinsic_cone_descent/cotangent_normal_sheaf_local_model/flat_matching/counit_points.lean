module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.point_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.section_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_mate_iso_criterion

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- The counit is invertible if every point locally factors through a test
representing sections of the direct image, with surjective scalar evaluation,
and the module admits linear extensions between generating tests. -/
theorem isIso_modulePullbackDirectImageCounit_of_points [HasBinaryProducts C]
    (φ : RingedToposMorphism R S) (N' : SheafOfModules.{w} (ringCatSheaf S))
    (good : D → Prop)
    (cover : ∀ U : D, Sieve.generate (fun V (_ : V ⟶ U) => good V) ∈ K U)
    (lift : ∀ (P : SheafOfModules.{w} (ringCatSheaf S)) (B V : D) (k : V ⟶ B),
      good B → good V →
      ∀ l : N'.val.obj (op B) →ₗ[(ringCatSheaf S).obj.obj (op B)] P.val.obj (op B),
      let e := fun m => (show N'.val.obj (op V) from N'.val.map k.op m)
      Submodule.span ((ringCatSheaf S).obj.obj (op V)) (Set.range e) = ⊤ ∧
      ∃ L : N'.val.obj (op V) →ₗ[(ringCatSheaf S).obj.obj (op V)] P.val.obj (op V),
        ∀ m, L (e m) = P.val.map k.op (l m))
    (H : ∀ (U : D) (W : C)
      (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U)),
      ∃ T ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f →
        ∃ (W' : C) (v : W' ⟶ W)
          (p' : (φ.geometric.L.obj
            ((presheafToSheaf J (Type w)).obj (yoneda.obj W'))).obj.obj (op U')),
          (φ.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U') p' =
              (φ.geometric.L.obj
                ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op p ∧
          ∃ (B : D) (g : U' ⟶ B)
            (z : (φ.geometric.L.obj
              ((presheafToSheaf J (Type w)).obj (yoneda.obj W'))).obj.obj (op B)),
            good B ∧ Function.Surjective (cotangentPulledBackRingSections φ.geometric φ.structureMap z) ∧
            ∀ (F : Sheaf K (Type w)),
              Function.Bijective (evaluateDirectImageSection (F := F) φ.geometric z) ∧
              ∀ s : (φ.geometric.R.obj F).obj.obj (op W'),
                evaluateDirectImageSection φ.geometric p' s =
                  F.obj.map g.op (evaluateDirectImageSection φ.geometric z s)) :
    IsIso ((modulePullbackDirectImageCounit R S φ).app N') := by
  let N := (moduleDirectImage φ).obj N'
  let P := (modulePullback R S φ).obj N
  let α := (modulePullbackDirectImageCounit R S φ).app N'
  let adj := modulePullbackDirectImageAdjunction R S φ
  let U₀ := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let U₁ := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let mate := modulePullbackMateOnTypes φ N N' α
  have hm : IsIso mate := by
    have h : adj.homEquiv N N' α = 𝟙 N := by
      apply (adj.homEquiv N N').symm.injective
      rw [Equiv.symm_apply_apply, Adjunction.homEquiv_symm_id]
      rfl
    unfold mate
    rw [modulePullbackMateOnTypes_apply, h]
    infer_instance
  apply modulePullback_isIso_of_section_lifts φ N N' α good cover
  intro U W p
  obtain ⟨T, hT, step⟩ := H U W p
  refine ⟨T, hT, ?_⟩
  intro U' f hf
  obtain ⟨W', v, p', hp, B, g, z, hB, hs, hz⟩ := step f hf
  let x (m : N.val.obj (op W')) : N'.val.obj (op B) :=
    evaluateDirectImageSection (F := U₁.obj N') φ.geometric z (mate.hom.app (op W') m)
  have hx : Function.Bijective x :=
    (hz (U₁.obj N')).1.comp ((asIso ((sheafToPresheaf J (Type w)).map mate)).app
      (op W')).toEquiv.bijective
  obtain ⟨l, hl⟩ := modulePullback_section_split φ N N' α z hs hx
  refine ⟨W', v, p', hp, ?_⟩
  intro V k hV
  obtain ⟨span, L, hL⟩ := lift P B V (k ≫ g) hB hV l
  have he (m : N.val.obj (op W')) :
      N'.val.map k.op (evaluateDirectImageSection (F := U₁.obj N')
        φ.geometric p' (mate.hom.app (op W') m)) =
      (show N'.val.obj (op V) from N'.val.map (k ≫ g).op (x m)) := by
    rw [(hz (U₁.obj N')).2]
    exact (N'.val.map_comp_apply g.op k.op (x m)).symm
  constructor
  · rw [← span]
    apply le_antisymm <;> apply Submodule.span_mono
    · rintro _ ⟨m, rfl⟩
      exact ⟨x m, (he m).symm⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨m, rfl⟩ := hx.surjective s
      exact ⟨m, he m⟩
  · refine ⟨L, ?_⟩
    intro m
    have hy : modulePullbackPointValue φ N p' m =
        P.val.map g.op (modulePullbackPointValue φ N z m) := by
      rw [modulePullbackPointValue_eq, modulePullbackPointValue_eq]
      exact (hz (U₁.obj P)).2 _
    exact (congrArg L (he m)).trans ((hL (x m)).trans (by
      rw [hy, show l (x m) = modulePullbackPointValue φ N z m from hl m]
      exact P.val.map_comp_apply g.op k.op _))

end HodgeAtoms.Stack
