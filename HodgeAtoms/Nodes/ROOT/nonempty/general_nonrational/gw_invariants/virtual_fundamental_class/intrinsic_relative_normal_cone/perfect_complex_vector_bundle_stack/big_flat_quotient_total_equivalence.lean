module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_quotient
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.section_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack


/-- Multiplication of a section of a sheaf of modules by a global function corresponds under
the unit-section equivalence to postcomposition with the global-sections scalar endomorphism. -/
theorem unitHomEquivTop_symm_smul {T : Scheme.{u}} (N : T.Modules)
    (r : Γ(T, ⊤)) (s : Γ(N, ⊤)) :
    (show 𝟙_ T.Modules ⟶ N from N.unitHomEquivTop.symm (r • s)) =
      (show 𝟙_ T.Modules ⟶ N from N.unitHomEquivTop.symm s) ≫
        Scheme.Modules.globalSectionsSmul N r := by
  apply N.unitHomEquivTop.injective
  change N.unitHomEquivTop (N.unitHomEquivTop.symm (r • s)) =
    N.unitHomEquivTop (N.unitHomEquivTop.symm s ≫
      Scheme.Modules.globalSectionsSmul N r)
  rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_comp,
    Equiv.apply_symm_apply, Scheme.Modules.globalSectionsSmul_app_top_apply]

set_option backward.isDefEq.respectTransparency false in
/-- For a scheme `V` and a map `d : M₀ ⟶ M₁` of finite locally free modules on `V`, the total
category of the abelian quotient stack of the sheaves of sections of `M₀` and `M₁` on the big flat
site of `V` is equivalent, over `V`, to the total category of the quotient of the total space of
`M₁` by translations through the total space of `M₀`; the equivalence commutes up to isomorphism
with the projections to schemes over `V`. -/
theorem exists_bigFlat_quotient_total_equivalence
    {V : Scheme.{0}} (M₀ M₁ : FiniteLocallyFreeSheaf V) (d : M₀ ⟶ M₁) :
    let J := Scheme.fppfTopology.over V
    let A : Sheaf J AddCommGrpCat.{0} :=
      ⟨M₀.obj.bigPresheaf.presheaf, by
        haveI : M₀.obj.IsQuasicoherent :=
          Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree M₀.obj M₀.property
        exact Scheme.Modules.isSheaf_bigPresheaf_of_le (F := M₀.obj)
          Scheme.fppfTopology_le_fpqcTopology⟩
    let B : Sheaf J AddCommGrpCat.{0} :=
      ⟨M₁.obj.bigPresheaf.presheaf, by
        haveI : M₁.obj.IsQuasicoherent :=
          Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree M₁.obj M₁.property
        exact Scheme.Modules.isSheaf_bigPresheaf_of_le (F := M₁.obj)
          Scheme.fppfTopology_le_fpqcTopology⟩
    let dA : A ⟶ B :=
      ObjectProperty.homMk
        ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).map
          ((Scheme.bigPresheafFunctor V).map d.hom))
    ∃ G : (abelianQuotientStack J A B dA).CoGrothendieck ⥤
        (quotientSlice (vectorBundleTranslationAction d).1.X
          (vectorBundleTranslationAction d).2.X).CoGrothendieck,
      G.IsEquivalence ∧
      Nonempty (G ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
        Pseudofunctor.CoGrothendieck.forget _ ⋙ 𝟭 (Over V)) := by
  intro J A B dA
  letI hM0 : M₀.obj.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree M₀.obj M₀.property
  letI hM1 : M₁.obj.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree M₁.obj M₁.property
  obtain ⟨e₀, he₀⟩ := exists_bigPresheaf_iso_pullbackSectionsPresheaf M₀
  obtain ⟨e₁, he₁⟩ := exists_bigPresheaf_iso_pullbackSectionsPresheaf M₁
  let P0 : Functor (Over V)ᵒᵖ Type := (pullbackSectionsPresheaf V).obj M₀
  let P1 : Functor (Over V)ᵒᵖ Type := (pullbackSectionsPresheaf V).obj M₁
  have h₀ : ∀ (U : Over V) (x y : A.obj.obj (op U)),
      let s (a : A.obj.obj (op U)) :
          𝟙_ ((Functor.id (Over V)).obj U).left.Modules ⟶
            (Scheme.Modules.pullback ((Functor.id (Over V)).obj U).hom).obj M₀.obj :=
        e₀.hom.app (op U) a
      s (x + y) = s x + s y := by
    intro U x y
    dsimp only
    rw [he₀ (op U) (x + y), he₀ (op U) x, he₀ (op U) y]
    exact unitHomEquivTop_symm_add _ _ _
  have h₁ : ∀ (U : Over V) (x y : B.obj.obj (op U)),
      let s (a : B.obj.obj (op U)) :
          𝟙_ ((Functor.id (Over V)).obj U).left.Modules ⟶
            (Scheme.Modules.pullback ((Functor.id (Over V)).obj U).hom).obj M₁.obj :=
        e₁.hom.app (op U) a
      s (x + y) = s x + s y := by
    intro U x y
    dsimp only
    rw [he₁ (op U) (x + y), he₁ (op U) x, he₁ (op U) y]
    exact unitHomEquivTop_symm_add _ _ _
  have hd : Functor.whiskerRight dA.hom (CategoryTheory.forget AddCommGrpCat) ≫ e₁.hom =
      e₀.hom ≫ Functor.whiskerLeft (Functor.id (Over V)).op
        ((pullbackSectionsPresheaf V).map d) := by
    ext T s
    change e₁.hom.app T (((Scheme.Modules.pullback T.unop.hom).map d.hom).app ⊤ s) =
      e₀.hom.app T s ≫ (Scheme.Modules.pullback T.unop.hom).map d.hom
    rw [he₁ T (((Scheme.Modules.pullback T.unop.hom).map d.hom).app ⊤ s),
      he₀ T s]
    let L := (Scheme.Modules.pullback T.unop.hom).obj M₀.obj
    let R := (Scheme.Modules.pullback T.unop.hom).obj M₁.obj
    change R.unitHomEquivTop.symm
        (((Scheme.Modules.pullback T.unop.hom).map d.hom).app ⊤ s) =
      L.unitHomEquivTop.symm s ≫ (Scheme.Modules.pullback T.unop.hom).map d.hom
    apply R.unitHomEquivTop.injective
    change R.unitHomEquivTop (R.unitHomEquivTop.symm
        (((Scheme.Modules.pullback T.unop.hom).map d.hom).app ⊤ s)) =
      R.unitHomEquivTop (L.unitHomEquivTop.symm s ≫
        (Scheme.Modules.pullback T.unop.hom).map d.hom)
    rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_comp,
      Equiv.apply_symm_apply]
  have hJ : (Functor.id (Over V)).inducedTopology
      (GrothendieckTopology.over Scheme.fppfTopology V) =
        Scheme.fppfTopology.over V := by
    have htop : (Scheme.fppfTopology.over V).toPrecoverage.toGrothendieck =
        Scheme.fppfTopology.over V := by
      apply le_antisymm
      · exact GrothendieckTopology.toGrothendieck_toPrecoverage_le _
      · intro X S hS
        simpa using Precoverage.generate_mem_toGrothendieck
          (((Scheme.fppfTopology.over V).arrows_mem_toPrecoverage_iff S).2 hS)
    have hrestrict : (Functor.id (Over V)).restrictedTopology
        (Scheme.fppfTopology.over V) = Scheme.fppfTopology.over V := by
      rw [Functor.restrictedTopology, Precoverage.comap_id]
      exact htop
    apply le_antisymm
    · calc
        (Functor.id (Over V)).inducedTopology (Scheme.fppfTopology.over V) ≤
            (Functor.id (Over V)).restrictedTopology (Scheme.fppfTopology.over V) :=
          Functor.inducedTopology_le_restrictedTopology
        _ = Scheme.fppfTopology.over V := hrestrict
    · rw [Functor.le_inducedTopology_iff]
      infer_instance
  obtain ⟨G, hG, hforget⟩ := exists_abelianQuotient_total_equivalence (J := J)
    (A := A) (B := B) (d := dA) (δ := d) (H := Functor.id (Over V)) hJ
    e₀ e₁ hd h₀ h₁
  refine ⟨G, hG, hforget⟩

end HodgeAtoms.Stack
