module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A representable morphism of Deligne–Mumford stacks that is smooth and surjective in the
atlas definition is representable with smooth and surjective projections. -/
@[blueprint "def.stack_layer.users.relative_duality.child3.atlas_implies_representable"]
theorem smoothSurjectiveDMStackHom_atlas_implies_representable
    {X' X : StackInGroupoids.{u}}
    (hX' : IsDeligneMumford X') (hX : IsDeligneMumford X)
    (g : StackInGroupoids.Hom X' X)
    (hrep : IsRepresentableWith (fun _ _ _ => True) g)
    (hatlas : SmoothSurjectiveDMStackHom hX' hX g) :
    IsRepresentableWith (fun _ _ _ => True) g ∧
      IsRepresentableWith (HoldsViaSome @Smooth) g ∧
      IsRepresentableWith (HoldsViaSome @Surjective) g := by
  have aux : (∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X'),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        IsRepresentableWith (HoldsViaSome @Smooth) (p.vcomp g) ∧
        IsRepresentableWith (HoldsViaSome @Surjective) (p.vcomp g)) →
      IsRepresentableWith (fun _ _ _ => True) g ∧
        IsRepresentableWith (HoldsViaSome @Smooth) g ∧
        IsRepresentableWith (HoldsViaSome @Surjective) g := by
    rintro ⟨U, p, hpE, hpS, hpSmooth, hpSurj⟩
    -- Combine étale and surjective for the atlas `p` on the surjective representative.
    have hpES : IsRepresentableWith
        (HoldsViaSome (fun {V W : Scheme.{u}} (e : V ⟶ W) => Etale e ∧ Surjective e)) p := by
      refine ⟨hpS.1, hpS.2.1, fun T t => ?_⟩
      obtain ⟨Re, hRe⟩ := hpE.2.2 T t
      obtain ⟨Rs, hRs⟩ := hpS.2.2 T t
      obtain ⟨φ, hφ⟩ := spaceRep_space_iso Re Rs
      obtain ⟨π, hπ⟩ := hRe
      let π' : EtalePresentation Rs.space :=
        ⟨π.U, π.a ≫ φ.hom, π.isEtaleAtlas.comp_iso φ⟩
      have heq : π'.a ≫ Rs.toBase = π.a ≫ Re.toBase := by
        simp only [π']
        rw [Category.assoc, hφ]
      have hsurjEvery := (holdsViaSome_iff_holdsViaEvery (P := @Surjective)
        (Or.inr (Or.inl rfl)) Rs.isAlgebraicSpace Rs.toBase).1 hRs
      refine ⟨Rs, π', ⟨?_, ?_⟩⟩
      · rw [heq]
        exact hπ
      · exact hsurjEvery π'
    -- Transfer a property `D` (smooth or surjective) from `p ≫ g` to `g`, backwards
    -- through the composite-projection lemma with properties `¬D`.
    have key : ∀ (D : MorphismProperty Scheme.{u}),
        (D = @Smooth ∨ D = @Surjective ∨ D = @Flat ∨ D = @LocallyOfFinitePresentation ∨
          D = @LocallyOfFiniteType) →
        IsRepresentableWith (HoldsViaSome D) (p.vcomp g) →
        IsRepresentableWith (HoldsViaSome D) g := by
      intro D hD hcompRep
      refine ⟨hrep.1, hrep.2.1, fun T t => ?_⟩
      obtain ⟨R, -⟩ := hrep.2.2 T t
      obtain ⟨Q, hQ⟩ := hcompRep.2.2 T t
      refine ⟨R, ?_⟩
      by_contra hnot
      obtain ⟨U₀, a₀, ha₀⟩ := R.isAlgebraicSpace.exists_etaleAtlas
      have hRneg : HoldsViaSome (fun {V W : Scheme.{u}} (e : V ⟶ W) => ¬ D e) R.toBase := by
        refine ⟨⟨U₀, a₀, ha₀⟩, fun hDmap => hnot ⟨⟨U₀, a₀, ha₀⟩, hDmap⟩⟩
      have hP : ∀ {X Y Z : Scheme.{u}} (k : X ⟶ Y) (l : Y ⟶ Z),
          (Etale k ∧ Surjective k) → ¬ D l → ¬ D (k ≫ l) := by
        intro X Y Z k l hk hl hkl
        apply hl
        have hsome : HoldsViaSome D (yoneda.map l) := by
          refine ⟨⟨X, yoneda.map k,
            (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff k).2 hk⟩, ?_⟩
          simpa using hkl
        have hevery := (holdsViaSome_iff_holdsViaEvery hD
          (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj Y)
          (yoneda.map l)).1 hsome
        have hid := hevery ⟨Y, 𝟙 _,
          TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩
        simpa using hid
      have hQneg := compositeProjection_of_comp
        (P₁ := fun {V W : Scheme.{u}} (e : V ⟶ W) => Etale e ∧ Surjective e)
        (P₂ := fun {V W : Scheme.{u}} (e : V ⟶ W) => ¬ D e)
        (P₃ := fun {V W : Scheme.{u}} (e : V ⟶ W) => ¬ D e)
        hP p g hpES T t R hRneg Q
      obtain ⟨πQ, hπQ⟩ := hQneg
      have hEveryQ := (holdsViaSome_iff_holdsViaEvery hD Q.isAlgebraicSpace Q.toBase).1 hQ
      exact hπQ (hEveryQ πQ)
    refine ⟨hrep, key @Smooth (Or.inl rfl) hpSmooth, ?_⟩
    exact key @Surjective (Or.inr (Or.inl rfl)) hpSurj
  exact aux ((smoothSurjectiveDMStackHom_iff hX' hX g).1 hatlas)

end HodgeAtoms.Stack
