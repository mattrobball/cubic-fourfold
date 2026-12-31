module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_alignment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.presentation_heq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_precomp
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_comparison

public section
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "sm(" f ")" => ofPresheafHom (yoneda.map f)
local notation "sc(" a "," b ")" =>
  (eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom (yoneda.map_comp a b)) ≪≫
    CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map a) (yoneda.map b))

/-- A compatible lift of the two chart projections identifies the
pasted presentation maps on the refined relative source. -/
theorem bigJFixed_ground_alignment {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    {h : StackInGroupoids.Hom B (schemeStack S)} {τ : StackInGroupoids.Hom Y X}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    {K : RelativeDmCotangentPresentation (f.vcomp h)}
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {c : (τ ≫ g : St[Y] ⟶ St[B]) ≅ f ≫ 𝟙 St[B]}
    {w : (τ ≫ (g.vcomp h) : St[Y] ⟶ St[schemeStack S]) ≅ (f.vcomp h) ≫ 𝟙 St[schemeStack S]}
    (hj : J.base = schemeStackSmoothAtlas S)
    (U : RelativeDmCotangentPresentationMap J G (𝟙 St[X]) h
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)))
    (P : RelativeDmCotangentPresentationMap G F τ (𝟙 St[B]) c)
    (A : RelativeDmCotangentPresentationMap J K τ (𝟙 _) w)
    {V : Scheme.{0}} (v : V ⟶ F.source.U) (k : V ⟶ K.source.U)
    (x : sm(k) ≫ K.source.map ≅ (sm(v)).vcomp F.source.map)
    (y : sm(k) ≫ sm(A.sourceMap) ≅ sm(v) ≫ sm(P.sourceMap) ≫ sm(U.sourceMap))
    (hxy : (α_ (sm(k)) (sm(A.sourceMap)) J.source.map) ≪≫
        (sm(k) ◁ᵢ A.sourceComm) ≪≫ (α_ (sm(k)) K.source.map τ).symm ≪≫ (x ▷ᵢ τ) =
      (y ▷ᵢ J.source.map) ≪≫ (α_ (sm(v)) (sm(P.sourceMap) ≫ sm(U.sourceMap)) J.source.map) ≪≫
        (sm(v) ◁ᵢ ((Bicategory.associator (B := SchPseudofunctor.{0}) (sm(P.sourceMap)) (sm(U.sourceMap)) J.source.map) ≪≫
    (sm(P.sourceMap) ◁ᵢ (U.sourceComm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) G.source.map))) ≪≫ P.sourceComm)) ≪≫
      (α_ (sm(v)) F.source.map τ).symm)
    {F' : RelativeDmCotangentPresentation f}
    (P' : RelativeDmCotangentPresentationMap G F' τ (𝟙 St[B]) c)
    (R : RelativeDmCotangentPresentationMap K F' (𝟙 St[Y]) h
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (f.vcomp h)))
    (hw : F'.source.U = V) (hm : HEq F'.source.map ((sm(v)).vcomp F.source.map))
    (hr : HEq P'.sourceMap (v ≫ P.sourceMap))
    (hd : HEq P'.sourceComm
      ((((sc(v,P.sourceMap) ▷ᵢ G.source.map) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) (sm(v)) (sm(P.sourceMap)) G.source.map)) ≪≫
        (sm(v) ◁ᵢ P.sourceComm)) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) (sm(v)) F.source.map τ).symm))
    (hr' : HEq R.sourceMap k)
    (hd' : HEq R.sourceComm (x ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0})
      ((sm(v)).vcomp F.source.map)).symm)) :
    HEq (P'.comp U) (R.comp A) := by
  rcases F' with ⟨B',⟨W,m,ms,mu⟩,q,i,o⟩
  change W = V at hw
  subst W
  have hm' : m = (sm(v)).vcomp F.source.map := eq_of_heq hm
  subst m
  let F' : RelativeDmCotangentPresentation f := ⟨B',⟨V,(sm(v)).vcomp F.source.map,ms,mu⟩,q,i,o⟩
  have hg : τ ≫ 𝟙 St[X] = 𝟙 St[Y] ≫ τ :=
    (Category.comp_id (obj := StackInGroupoids.{0}) τ).trans (Category.id_comp (obj := StackInGroupoids.{0}) τ).symm
  have hh : 𝟙 St[B] ≫ h = h ≫ 𝟙 St[schemeStack S] :=
    (Category.id_comp (obj := StackInGroupoids.{0}) h).trans (Category.comp_id (obj := StackInGroupoids.{0}) h).symm
  suffices H : (P'.comp U).sourceMap = (R.comp A).sourceMap ∧
      HEq (P'.comp U).sourceComm (R.comp A).sourceComm from
    bigJFixed_presentation_heq J F' hj _ _ hg hh H.1 H.2
  cases P' with
  | mk p₁ b₁ c₁ e₁ q₁ o₁ =>
   cases R with
   | mk p₂ b₂ c₂ e₂ q₂ o₂ =>
    have hr₀ : p₁ = v ≫ P.sourceMap := eq_of_heq hr
    have hrr : p₂ = k := eq_of_heq hr'
    subst p₁ p₂
    let P₀ : RelativeDmCotangentPresentationMap G F' τ (𝟙 St[B]) c :=
      ⟨v ≫ P.sourceMap,b₁,c₁,e₁,q₁,o₁⟩
    let R₀ : RelativeDmCotangentPresentationMap K F' (𝟙 St[Y]) h
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (f.vcomp h)) :=
      ⟨k,b₂,c₂,e₂,q₂,o₂⟩
    change (P₀.comp U).sourceMap = (R₀.comp A).sourceMap ∧ HEq (P₀.comp U).sourceComm (R₀.comp A).sourceComm
    obtain ⟨s,h₁⟩ := (P₀.comp_atlasCells U).1
    obtain ⟨t,h₂⟩ := (R₀.comp_atlasCells A).1
    have eq₁ := eq_of_heq hd
    have eq₂ := eq_of_heq hd'
    change P₀.sourceComm = _ at eq₁
    change R₀.sourceComm = _ at eq₂
    rw [h₁,h₂,eq₁,eq₂]
    have H := bigJFixed_source_alignment (X := X) (Y := Y) v P.sourceMap U.sourceMap
      (v ≫ P.sourceMap) k A.sourceMap (P₀.comp U).sourceMap (R₀.comp A).sourceMap F.source.map G.source.map J.source.map K.source.map
      τ P.sourceComm U.sourceComm A.sourceComm x y sc(v,P.sourceMap) s t hxy
    simp only [Iso.trans_assoc] at H ⊢
    exact H
end HodgeAtoms.Stack
