module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FppfApplication.FiniteDomination

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Near each point of the target, a quasi-finite, separated, universally open surjection has,
after an etale base change, a finite surjective piece. -/
private theorem exists_etale_finite_piece {V S : Scheme.{u}}
    (f : V ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [UniversallyOpen f] [Surjective f] (s : S) :
    ∃ (E : Scheme.{u}) (e : E ⟶ S) (T : Scheme.{u}) (h : T ⟶ E) (t : T ⟶ V),
      Etale e ∧ s ∈ Set.range e ∧ IsFinite h ∧ Surjective h ∧ t ≫ f = h ≫ e := by
  obtain ⟨v, hv⟩ := f.surjective s
  obtain ⟨U, g, hg, -, V', W', v', -, hfin, hv'⟩ :=
    exists_etale_isCompl_of_quasiFiniteAt f hv (f.quasiFiniteAt v)
  let q : V'.toScheme ⟶ U := V'.ι ≫ pullback.snd f g
  have hqfin : IsFinite q := hfin
  have hqo : UniversallyOpen q := by dsimp only [q]; infer_instance
  let O : U.Opens := ⟨Set.range q, q.isOpenMap.isOpen_range⟩
  let w : V'.toScheme := v'
  have hw : (pullback.fst f g) (V'.ι w) = v := hv'
  have hqg : q ≫ g = V'.ι ≫ pullback.fst f g ≫ f := by
    simp only [q, Category.assoc, pullback.condition]
  have hu : g (q w) = s := by
    have h1 := congrArg (fun r : V'.toScheme ⟶ S => r w) hqg
    simp only [Scheme.Hom.comp_apply] at h1
    rw [h1, hw, hv]
  refine ⟨O.toScheme, O.ι ≫ g, (q ⁻¹ᵁ O).toScheme, q ∣_ O,
    (q ⁻¹ᵁ O).ι ≫ V'.ι ≫ pullback.fst f g, inferInstance, ?_, inferInstance, ?_, ?_⟩
  · let o : O.toScheme := ⟨q w, w, rfl⟩
    refine ⟨o, ?_⟩
    have h2 : (O.ι ≫ g) o = g (O.ι o) := Scheme.Hom.comp_apply _ _ _
    exact h2.trans hu
  · refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x.2
    have hyO : y ∈ q ⁻¹ᵁ O := ⟨y, rfl⟩
    refine ⟨⟨y, hyO⟩, Subtype.ext ?_⟩
    exact (morphismRestrict_base_coe q O ⟨y, hyO⟩).trans hy
  · rw [morphismRestrict_ι_assoc]
    simp only [q, Category.assoc, pullback.condition]

/-- A quasi-finite, separated, universally open surjection `V ⟶ S` onto a quasi-compact and
quasi-separated scheme lifts, over a finite surjective `S' ⟶ S`, Zariski locally on `S'` and after
finite surjective covers of the members of a finite quasi-compact open cover. -/
theorem quasiFinite_finiteLocalLift {V S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (f : V ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [UniversallyOpen f] [Surjective f] :
    ∃ (S' : Scheme.{u}) (g : S' ⟶ S) (J : Type u) (_ : Finite J) (_ : Nonempty J)
      (W : J → S'.Opens),
      IsFinite g ∧ Surjective g ∧ (⨆ i, W i) = ⊤ ∧ (∀ i, IsCompact (W i : Set S')) ∧
        ∀ i, ∃ (T : Scheme.{u}) (h : T ⟶ (W i).toScheme) (t : T ⟶ V),
          IsFinite h ∧ Surjective h ∧ t ≫ f = h ≫ (W i).ι ≫ g := by
  classical
  choose E e T h t he hs hfin hsurj heq using exists_etale_finite_piece f
  have hcov : Presieve.ofArrows E e ∈ Scheme.fppfPrecoverage S := by
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x => ⟨x, hs x⟩, fun i => by
      have := he i
      exact ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨S', g, hgfin, hgsurj, -, J, U, hU, hfac⟩ :=
    Stacks.AlgebraicGeometry.exists_finite_surjective_openCover_factorization_of_mem_fppfPrecoverage
      E e hcov
  choose i l hl using hfac
  have : CompactSpace S' := QuasiCompact.compactSpace_of_compactSpace g
  have hpt : ∀ p : S', ∃ (c : J) (O : S'.Opens), IsAffineOpen O ∧ p ∈ O ∧ O ≤ U c := by
    intro p
    have hp : p ∈ (⨆ c, U c) := by rw [hU]; trivial
    obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    obtain ⟨_, ⟨O, hO, rfl⟩, hpO, hOU⟩ :=
      S'.isBasis_affineOpens.exists_subset_of_mem_open hc (U c).isOpen
    exact ⟨c, O, hO, hpO, hOU⟩
  choose c O hOaff hpO hOU using hpt
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover (fun p => (O p : Set S'))
    (fun p => (O p).isOpen.mem_nhds (hpO p))
  refine ⟨S', g, Option F, inferInstance, inferInstance, fun k => k.elim ⊥ fun q => O q.1,
    hgfin, hgsurj, ?_, ?_, ?_⟩
  · refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => ?_)
    have hx : x ∈ ⋃ p ∈ F, (O p : Set S') := by rw [hF]; trivial
    obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨some ⟨p, hpF⟩, hxp⟩
  · rintro (_ | q)
    · exact isCompact_empty
    · exact (hOaff q.1).isCompact
  · rintro (_ | ⟨p, hp⟩)
    · change ∃ (T : Scheme.{u}) (h' : T ⟶ (⊥ : S'.Opens).toScheme) (t' : T ⟶ V),
        IsFinite h' ∧ Surjective h' ∧ t' ≫ f = h' ≫ (⊥ : S'.Opens).ι ≫ g
      have : IsEmpty (⊥ : S'.Opens).toScheme := ⟨fun x => x.2⟩
      exact ⟨(⊥ : S'.Opens).toScheme, 𝟙 _, isInitialOfIsEmpty.to V, inferInstance, inferInstance,
        isInitialOfIsEmpty.hom_ext _ _⟩
    change ∃ (T : Scheme.{u}) (h' : T ⟶ (O p).toScheme) (t' : T ⟶ V),
      IsFinite h' ∧ Surjective h' ∧ t' ≫ f = h' ≫ (O p).ι ≫ g
    have := hfin (i (c p))
    have := hsurj (i (c p))
    let a : (O p).toScheme ⟶ E (i (c p)) := S'.homOfLE (hOU p) ≫ l (c p)
    refine ⟨pullback (h (i (c p))) a, pullback.snd _ _, pullback.fst _ _ ≫ t (i (c p)),
      inferInstance, inferInstance, ?_⟩
    rw [Category.assoc, heq, pullback.condition_assoc]
    simp only [a, Category.assoc]
    rw [← hl, Scheme.homOfLE_ι_assoc]

end HodgeAtoms.Stack
