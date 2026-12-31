module
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.RepresentedBy
public import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- A section of a presheaf over `S` on an `S`-scheme `T` whose image lies in an open `V ⊆ S`
lifts uniquely through a representative over `V`. -/
theorem existsUnique_chart_lift {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ Type u) (V : S.Opens)
    {H : Over V.toScheme} (r : ((Over.map V.ι).op ⋙ P).RepresentableBy H)
    (T : Over S) (hT : Set.range T.hom ⊆ (V : Set S)) (x : P.obj (op T)) :
    ∃! b : T ⟶ (Over.map V.ι).obj H, P.map b.op (r.homEquiv (𝟙 H)) = x := by
  have hT' : Set.range T.hom ⊆ Set.range V.ι := by
    rwa [Scheme.Opens.range_ι]
  let t' : T.left ⟶ V.toScheme := IsOpenImmersion.lift V.ι T.hom hT'
  have ht' : t' ≫ V.ι = T.hom := IsOpenImmersion.lift_fac V.ι T.hom hT'
  let T' : Over V.toScheme := Over.mk t'
  let e : (Over.map V.ι).obj T' ≅ T :=
    Over.isoMk (Iso.refl T.left) (by simp [T', ht'])
  have hmap : ∀ g : T' ⟶ H,
      P.map ((Over.map V.ι).map g).op (r.homEquiv (𝟙 H)) = r.homEquiv g := fun g =>
    (r.homEquiv_eq g).symm
  let c : T' ⟶ H := r.homEquiv.symm (P.map e.hom.op x)
  refine ⟨e.inv ≫ (Over.map V.ι).map c, ?_, ?_⟩
  · dsimp only
    rw [op_comp, Functor.map_comp_apply, hmap c, Equiv.apply_symm_apply,
      ← Functor.map_comp_apply, ← op_comp, e.inv_hom_id, op_id, P.map_id, types_id_apply]
  · intro b' hb'
    let g : T' ⟶ H := Over.homMk (e.hom ≫ b').left (by
      apply (cancel_mono V.ι).mp
      rw [Category.assoc]
      exact Over.w (e.hom ≫ b'))
    have hg : (Over.map V.ι).map g = e.hom ≫ b' := Over.OverMorphism.ext rfl
    have hgc : g = c := r.homEquiv.injective (by
      rw [← hmap g, hg, op_comp, Functor.map_comp_apply, hb', Equiv.apply_symm_apply])
    rw [← hgc, hg, Iso.inv_hom_id_assoc]

/-- A Zariski sheaf over `S` that is Zariski-locally representable by proper schemes over open
subschemes of `S` is globally representable by a proper `S`-scheme. -/
theorem exists_isProper_representableBy_of_local {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ Type u)
    (hP : Presheaf.IsSheaf (Scheme.zariskiTopology.over S) P)
    (h : ∀ s : S, ∃ (V : S.Opens) (H : Over V.toScheme), s ∈ V ∧ IsProper H.hom ∧
      Nonempty (((Over.map V.ι).op ⋙ P).RepresentableBy H)) :
    ∃ H : Over S, IsProper H.hom ∧ Nonempty (P.RepresentableBy H) := by
  choose V H hs hprop hr using h
  let r : ∀ s, ((Over.map (V s).ι).op ⋙ P).RepresentableBy (H s) := fun s => (hr s).some
  let X : S → Over S := fun s => (Over.map (V s).ι).obj (H s)
  let ξ : ∀ s, P.obj (op (X s)) := fun s => (r s).homEquiv (𝟙 (H s))
  have hrange : ∀ (s : S) {T : Over S} (b : T ⟶ X s), Set.range T.hom ⊆ (V s : Set S) := by
    rintro s T b _ ⟨t, rfl⟩
    have hw : T.hom = (b.left ≫ (H s).hom) ≫ (V s).ι := by
      rw [Category.assoc]
      exact (Over.w b).symm
    rw [hw, Scheme.Hom.comp_apply, ← Scheme.Opens.range_ι (V s)]
    exact ⟨(b.left ≫ (H s).hom) t, rfl⟩
  have hrep : P.IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable_of_isSheaf_over P hP X ξ
      (fun s T a b hab =>
        (existsUnique_chart_lift P (V s) (r s) T (hrange s a) (P.map a.op (ξ s))).unique
          rfl hab.symm)
      (fun s T x => by
        refine ⟨T.hom ⁻¹ᵁ V s, fun W a => ⟨?_, ?_⟩⟩
        · rintro ⟨b, -⟩ _ ⟨w, rfl⟩
          have h1 : (a.left ≫ T.hom) w ∈ (V s : Set S) := by
            rw [Over.w a]
            exact hrange s b ⟨w, rfl⟩
          rw [Scheme.Hom.comp_apply] at h1
          exact h1
        · intro ha
          have hW : Set.range W.hom ⊆ (V s : Set S) := by
            rintro _ ⟨w, rfl⟩
            rw [← Over.w a, Scheme.Hom.comp_apply]
            exact ha ⟨w, rfl⟩
          obtain ⟨b, hb, -⟩ := existsUnique_chart_lift P (V s) (r s) W hW (P.map a.op x)
          exact ⟨b, hb.symm⟩)
      (fun T x t => by
        let s : S := T.hom t
        let U : T.left.Opens := T.hom ⁻¹ᵁ V s
        let W : Over S := Over.mk (U.ι ≫ T.hom)
        let a : W ⟶ T := Over.homMk U.ι rfl
        have hW : Set.range W.hom ⊆ (V s : Set S) := by
          rintro _ ⟨w, rfl⟩
          have hw : U.ι w ∈ (U : Set T.left) := by
            rw [← Scheme.Opens.range_ι U]
            exact ⟨w, rfl⟩
          exact hw
        obtain ⟨b, hb, -⟩ := existsUnique_chart_lift P (V s) (r s) W hW (P.map a.op x)
        have htU : t ∈ (U : Set T.left) := hs s
        rw [← Scheme.Opens.range_ι U] at htU
        exact ⟨s, W, a, b, htU, hb.symm⟩)
  let ρ : P.RepresentableBy P.reprX := P.representableBy
  refine ⟨P.reprX, ?_, ⟨ρ⟩⟩
  have hcov : TopologicalSpace.IsOpenCover V :=
    top_le_iff.mp fun s _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hs s⟩
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper)
    (S.openCoverOfIsOpenCover V hcov) fun s => ?_
  let β : X s ⟶ P.reprX := ρ.homEquiv.symm (ξ s)
  have hβ : ∀ {T : Over S} (b : T ⟶ X s), ρ.homEquiv (b ≫ β) = P.map b.op (ξ s) := by
    intro T b
    rw [ρ.homEquiv_comp, Equiv.apply_symm_apply]
  let mkT (c : PullbackCone P.reprX.hom (V s).ι) : Over S := Over.mk (c.snd ≫ (V s).ι)
  let mkf (c : PullbackCone P.reprX.hom (V s).ι) : mkT c ⟶ P.reprX := Over.homMk c.fst c.condition
  have hT : ∀ c : PullbackCone P.reprX.hom (V s).ι, Set.range (mkT c).hom ⊆ (V s : Set S) := by
    rintro c _ ⟨w, rfl⟩
    rw [← Scheme.Opens.range_ι (V s)]
    exact ⟨c.snd w, by simp [mkT]⟩
  let huniq (c : PullbackCone P.reprX.hom (V s).ι) :=
    existsUnique_chart_lift P (V s) (r s) (mkT c) (hT c) (ρ.homEquiv (mkf c))
  have hsq : IsPullback β.left (H s).hom P.reprX.hom (V s).ι := by
    refine ⟨⟨Over.w β⟩, ⟨PullbackCone.IsLimit.mk (Over.w β)
      (fun c => (huniq c).choose.left) ?_ ?_ ?_⟩⟩
    · intro c
      have hcomp : (huniq c).choose ≫ β = mkf c :=
        ρ.homEquiv.injective (by rw [hβ, (huniq c).choose_spec.1])
      exact congrArg Over.Hom.left hcomp
    · intro c
      apply (cancel_mono (V s).ι).mp
      rw [Category.assoc]
      exact Over.w (huniq c).choose
    · intro c m hm₁ hm₂
      let m' : mkT c ⟶ X s := Over.homMk m (by
        change m ≫ (H s).hom ≫ (V s).ι = c.snd ≫ (V s).ι
        rw [← Category.assoc, hm₂])
      have hm' : m' ≫ β = mkf c := Over.OverMorphism.ext hm₁
      have heq : m' = (huniq c).choose :=
        (huniq c).choose_spec.2 m' (by
          dsimp only
          change P.map m'.op (ξ s) = ρ.homEquiv (mkf c)
          rw [← hβ m', hm'])
      exact congrArg Over.Hom.left heq
  change IsProper (pullback.snd P.reprX.hom (V s).ι)
  rw [← hsq.isoPullback_inv_snd]
  have := hprop s
  infer_instance

end HodgeAtoms.BihomogeneousHilbert
