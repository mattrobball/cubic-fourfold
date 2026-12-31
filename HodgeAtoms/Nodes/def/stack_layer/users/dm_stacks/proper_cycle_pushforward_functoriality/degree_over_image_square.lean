module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardClosedImmersionSquare
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardPrincipalDivisor

/-!
# The degree over the image in a commuting square of algebraic spaces

For a commuting square of good algebraic spaces `A -> B`, `A -> X`, `B -> Y`, `X -> Y`
over a dimension situation `D`, with integral closed subspaces `Z` of `A`, `W` of `B` and
`U` of `X` whose ambient generic points `xi`, `eta`, `zeta` satisfy that the top map sends
`xi` to `eta` and the left map sends `xi` to `zeta`, the two routes around the square give
the same degree: the degree of `Z` over its image along the left map times the degree of
`U` over its image along the bottom map equals the degree of `Z` over its image along the
top map times the degree of `W` over its image along the right map. No injectivity,
separability, properness or finiteness assumption is made: degrees are read as natural
numbers, with the infinite case read as `0`. This is the reusable algebraic-space bridge
for the weighted degree formula of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The degree over the image in a commuting square of algebraic spaces: see the file
docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one.degree_over_image_square"]
theorem degreeOverImage_square {D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u}}
    {A B X Y : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sA : A ⟶ D.space) (sB : B ⟶ D.space) (sX : X ⟶ D.space) (sY : Y ⟶ D.space)
    (hA : D.IsGood sA) (hB : D.IsGood sB) (hX : D.IsGood sX) (hY : D.IsGood sY)
    (t : A ⟶ B) (l : A ⟶ X) (r : B ⟶ Y) (b : X ⟶ Y)
    (hsq : t ≫ r = l ≫ b)
    (Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem A)
    (W : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem B)
    (U : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X)
    {ξ : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem A}
    {η : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem B}
    {ζ : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem X}
    (hξ : Z.ambientGenericPoint D.site D.base D.base_mem = ξ)
    (hη : W.ambientGenericPoint D.site D.base D.base_mem = η)
    (hζ : U.ambientGenericPoint D.site D.base D.base_mem = ζ)
    (ht : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A t ξ = η)
    (hl : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A l ξ = ζ) :
    Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sA sX hA hX l Z *
        Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX sY hX hY b U =
      Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sA sB hA hB t Z *
        Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sB sY hB hY r W := by
  set hdecA : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem A :=
    D.isDecentSpace_of_isGood sA hA with hdecA_def
  set hdecB : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem B :=
    D.isDecentSpace_of_isGood sB hB with hdecB_def
  set hdecX : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem X :=
    D.isDecentSpace_of_isGood sX hX with hdecX_def
  set hdecY : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem Y :=
    D.isDecentSpace_of_isGood sY hY with hdecY_def
  have castFinrank : ∀ {P : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
      (hdecP : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem P)
      {Afld : Type u} [Field Afld]
      {p q : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem P} (h : p = q)
      (φ : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem P hdecP p →+* Afld),
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem P hdecP p)
          Afld _ _ φ.toAlgebra.toModule =
        @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem P hdecP q)
          Afld _ _ (h ▸ φ).toAlgebra.toModule := by
    intro P hdecP Afld _ p q h φ
    subst h
    rfl
  have castCast : ∀ {P : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
      (hdecP : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem P)
      {Afld : Type u} [Field Afld]
      {p q : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem P} (h : p = q)
      (φ : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem P hdecP p →+* Afld),
      (h.symm ▸ (h ▸ φ) :
        Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem P hdecP p →+* Afld) = φ := by
    intro P hdecP Afld _ p q h φ
    subst h
    rfl
  have inducedConditions : ∀ {P Q : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤
        Type u}
      (hdecP : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem P)
      (hdecQ : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem Q)
      (f : P ⟶ Q) (x : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem P)
      {p : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem Q}
      (hp : p = Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem P f x)
      (φ : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Q hdecQ p →+*
        Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem P hdecP x),
      Stacks.AlgebraicGeometry.Space.IsInducedResidueFieldHom D.site D.base D.base_mem P Q hdecP hdecQ f x
          (hp ▸ φ) ↔
        ∃ g : (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem P
              hdecP x).val.siteObject D.site D.base D.base_mem P ⟶
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem Q
              hdecQ p).val.siteObject D.site D.base D.base_mem Q,
          D.site.inclusion.map g.left = AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) ∧
            yoneda.map g ≫ Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base
                D.base_mem Q hdecQ p =
              Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base D.base_mem P hdecP x ≫ f := by
    intro P Q hdecP hdecQ f x p hp φ
    subst hp
    exact Iff.rfl
  have compConditions : ∀ {P Q R : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤
        Type u}
      (hdecP : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem P)
      (hdecQ : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem Q)
      (hdecR : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem R)
      (f : P ⟶ Q) (g : Q ⟶ R) (x : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem P)
      {p : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem Q}
      {θ : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem R}
      (φ : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Q hdecQ p →+*
        Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem P hdecP x)
      (ψ : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem R hdecR θ →+*
        Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Q hdecQ p),
      (∃ gf : (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem P
              hdecP x).val.siteObject D.site D.base D.base_mem P ⟶
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem Q
              hdecQ p).val.siteObject D.site D.base D.base_mem Q,
          D.site.inclusion.map gf.left = AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) ∧
            yoneda.map gf ≫ Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base
                D.base_mem Q hdecQ p =
              Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base D.base_mem P hdecP x ≫ f) →
      (∃ gg : (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem Q
              hdecQ p).val.siteObject D.site D.base D.base_mem Q ⟶
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem R
              hdecR θ).val.siteObject D.site D.base D.base_mem R,
          D.site.inclusion.map gg.left = AlgebraicGeometry.Spec.map (CommRingCat.ofHom ψ) ∧
            yoneda.map gg ≫ Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base
                D.base_mem R hdecR θ =
              Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base D.base_mem Q hdecQ p ≫ g) →
      ∃ gc : (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem P
              hdecP x).val.siteObject D.site D.base D.base_mem P ⟶
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem R
              hdecR θ).val.siteObject D.site D.base D.base_mem R,
          D.site.inclusion.map gc.left =
              AlgebraicGeometry.Spec.map (CommRingCat.ofHom (φ.comp ψ)) ∧
            yoneda.map gc ≫ Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base
                D.base_mem R hdecR θ =
              Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base D.base_mem P hdecP x ≫
                (f ≫ g) := by
    intro P Q R hdecP hdecQ hdecR f g x p θ φ ψ hf hg
    obtain ⟨gf, hspecf, hsqf⟩ := hf
    obtain ⟨gg, hspecg, hsqg⟩ := hg
    refine ⟨gf ≫ gg, ?_, ?_⟩
    · simp only [CategoryTheory.Over.comp_left, Functor.map_comp, hspecf, hspecg]
      simp [CommRingCat.ofHom_comp]
    · calc yoneda.map (gf ≫ gg) ≫ Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base
            D.base_mem R hdecR θ
          = yoneda.map gf ≫ (yoneda.map gg ≫
              Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base D.base_mem R hdecR θ) := by
            simp only [Functor.map_comp, Category.assoc]
        _ = yoneda.map gf ≫ (Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base
              D.base_mem Q hdecQ p ≫ g) := by rw [hsqg]
        _ = (yoneda.map gf ≫ Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base
              D.base_mem Q hdecQ p) ≫ g := by rw [Category.assoc]
        _ = (Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base D.base_mem P hdecP x ≫
              f) ≫ g := by rw [hsqf]
        _ = Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base D.base_mem P hdecP x ≫
              (f ≫ g) := by rw [Category.assoc]
  set φt := Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem A B hB.1 hdecA hdecB
    t ξ with hφt_def
  set φl := Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem A X hX.1 hdecA hdecX
    l ξ with hφl_def
  set φr := Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem B Y hY.1 hdecB hdecY
    r η with hφr_def
  set φb := Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem X Y hY.1 hdecX hdecY
    b ζ with hφb_def
  have hθ : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem B r η =
      Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ := by
    rw [← ht, ← hl, ← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply,
      ← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply, hsq]
  set φt' : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem B hdecB η →+*
      Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ :=
    ht ▸ φt with hφt'_def
  set φl' : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X hdecX ζ →+*
      Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ :=
    hl ▸ φl with hφl'_def
  set φr' : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
        (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ) →+*
      Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem B hdecB η :=
    hθ ▸ φr with hφr'_def
  have e_t : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sA sB hA hB t Z =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem B hdecB η)
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        φt'.toAlgebra.toModule := by
    rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage_eq_functionFieldDegree,
      Stacks.AlgebraicGeometry.Space.functionFieldDegree_eq_finrank_of_ambientGenericPoint_eq
        D sA hA sB hB t Z hξ]
    exact castFinrank hdecB ht φt
  have e_l : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sA sX hA hX l Z =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X hdecX ζ)
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        φl'.toAlgebra.toModule := by
    rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage_eq_functionFieldDegree,
      Stacks.AlgebraicGeometry.Space.functionFieldDegree_eq_finrank_of_ambientGenericPoint_eq
        D sA hA sX hX l Z hξ]
    exact castFinrank hdecX hl φl
  have e_b : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX sY hX hY b U =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X hdecX ζ) _ _
        φb.toAlgebra.toModule := by
    rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage_eq_functionFieldDegree,
      Stacks.AlgebraicGeometry.Space.functionFieldDegree_eq_finrank_of_ambientGenericPoint_eq
        D sX hX sY hY b U hζ]
  have e_r : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sB sY hB hY r W =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem B hdecB η) _ _
        φr'.toAlgebra.toModule := by
    rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage_eq_functionFieldDegree,
      Stacks.AlgebraicGeometry.Space.functionFieldDegree_eq_finrank_of_ambientGenericPoint_eq
        D sB hB sY hY r W hη]
    exact castFinrank hdecY hθ φr
  have towerL : @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X
          hdecX ζ)
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        φl'.toAlgebra.toModule *
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X hdecX ζ) _ _
        φb.toAlgebra.toModule =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        (φl'.comp φb).toAlgebra.toModule := by
    letI := φl'.toAlgebra
    letI := φb.toAlgebra
    letI := (φl'.comp φb).toAlgebra
    have hTower : IsScalarTower (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y
          hdecY (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X hdecX ζ)
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) :=
      IsScalarTower.of_algebraMap_eq fun x => by
        change (φl'.comp φb) x = φl' (φb x)
        rfl
    rw [Nat.mul_comm]
    exact Module.finrank_mul_finrank _ _ _
  have towerR : @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem B
          hdecB η)
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        φt'.toAlgebra.toModule *
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem B hdecB η) _ _
        φr'.toAlgebra.toModule =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        (φt'.comp φr').toAlgebra.toModule := by
    letI := φt'.toAlgebra
    letI := φr'.toAlgebra
    letI := (φt'.comp φr').toAlgebra
    have hTower : IsScalarTower (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y
          hdecY (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem B hdecB η)
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) :=
      IsScalarTower.of_algebraMap_eq fun x => by
        change (φt'.comp φr') x = φt' (φr' x)
        rfl
    rw [Nat.mul_comm]
    exact Module.finrank_mul_finrank _ _ _
  have cond_l := (inducedConditions hdecA hdecX l ξ hl.symm φl').mp (by
    rw [hφl'_def, castCast hdecX hl φl]
    exact Stacks.AlgebraicGeometry.Space.residueFieldHom_spec D.site D.base D.base_mem A X hX.1 hdecA
      hdecX l ξ)
  have cond_b := (inducedConditions hdecX hdecY b ζ (Eq.refl _) φb).mp (by
    exact Stacks.AlgebraicGeometry.Space.residueFieldHom_spec D.site D.base D.base_mem X Y hY.1 hdecX
      hdecY b ζ)
  have cond_t := (inducedConditions hdecA hdecB t ξ ht.symm φt').mp (by
    rw [hφt'_def, castCast hdecB ht φt]
    exact Stacks.AlgebraicGeometry.Space.residueFieldHom_spec D.site D.base D.base_mem A B hB.1 hdecA
      hdecB t ξ)
  have cond_r := (inducedConditions hdecB hdecY r η hθ.symm φr').mp (by
    rw [hφr'_def, castCast hdecY hθ φr]
    exact Stacks.AlgebraicGeometry.Space.residueFieldHom_spec D.site D.base D.base_mem B Y hY.1 hdecB
      hdecY r η)
  have hpL : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ =
      Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A (l ≫ b) ξ := by
    rw [Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply, hl]
  have hpR : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ =
      Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A (t ≫ r) ξ := by
    rw [Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply, ht, hθ]
  have uniqL : (hpL ▸ (φl'.comp φb) :
        Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A (l ≫ b) ξ) →+*
        Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) =
      Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem A Y hY.1 hdecA hdecY
        (l ≫ b) ξ := by
    apply (Stacks.AlgebraicGeometry.Space.existsUnique_isInducedResidueFieldHom D.site D.base D.base_mem
      A Y hY.1 hdecA hdecY (l ≫ b) ξ).unique
    · exact (inducedConditions hdecA hdecY (l ≫ b) ξ hpL (φl'.comp φb)).mpr
        (compConditions hdecA hdecX hdecY l b ξ φl' φb cond_l cond_b)
    · exact Stacks.AlgebraicGeometry.Space.residueFieldHom_spec D.site D.base D.base_mem A Y hY.1 hdecA
        hdecY (l ≫ b) ξ
  have uniqR : (hpR ▸ (φt'.comp φr') :
        Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A (t ≫ r) ξ) →+*
        Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) =
      Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem A Y hY.1 hdecA hdecY
        (t ≫ r) ξ := by
    apply (Stacks.AlgebraicGeometry.Space.existsUnique_isInducedResidueFieldHom D.site D.base D.base_mem
      A Y hY.1 hdecA hdecY (t ≫ r) ξ).unique
    · exact (inducedConditions hdecA hdecY (t ≫ r) ξ hpR (φt'.comp φr')).mpr
        (compConditions hdecA hdecB hdecY t r ξ φt' φr' cond_t cond_r)
    · exact Stacks.AlgebraicGeometry.Space.residueFieldHom_spec D.site D.base D.base_mem A Y hY.1 hdecA
        hdecY (t ≫ r) ξ
  have crossL : @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y
          hdecY (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        (φl'.comp φb).toAlgebra.toModule =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A (l ≫ b) ξ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        (Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem A Y hY.1 hdecA hdecY
          (l ≫ b) ξ).toAlgebra.toModule := by
    rw [castFinrank hdecY hpL (φl'.comp φb), uniqL]
  have crossR : @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y
          hdecY (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X b ζ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        (φt'.comp φr').toAlgebra.toModule =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A (t ≫ r) ξ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        (Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem A Y hY.1 hdecA hdecY
          (t ≫ r) ξ).toAlgebra.toModule := by
    rw [castFinrank hdecY hpR (φt'.comp φr'), uniqR]
  have crossMid : @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y
          hdecY (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A (l ≫ b) ξ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        (Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem A Y hY.1 hdecA hdecY
          (l ≫ b) ξ).toAlgebra.toModule =
      @Module.finrank (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hdecY
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem A (t ≫ r) ξ))
        (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem A hdecA ξ) _ _
        (Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem A Y hY.1 hdecA hdecY
          (t ≫ r) ξ).toAlgebra.toModule := by
    rw [← hsq]
  rw [e_l, e_b, e_t, e_r, towerL, towerR, crossL, crossR, crossMid]

end HodgeAtoms.Stack
