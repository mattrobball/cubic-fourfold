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

/-- Refine only the relative source so that the absolute and relative comparisons
give the same map of presentations after pasting. -/
theorem bigJFixed_ground_compare {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    {h : StackInGroupoids.Hom B (schemeStack S)} {τ : StackInGroupoids.Hom Y X}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    {K : RelativeDmCotangentPresentation (f.vcomp h)}
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {c : (τ ≫ g : St[Y] ⟶ St[B]) ≅ f ≫ 𝟙 St[B]}
    {w : (τ ≫ (g.vcomp h) : St[Y] ⟶ St[schemeStack S]) ≅ (f.vcomp h) ≫ 𝟙 St[schemeStack S]}
    (hj : J.base = schemeStackSmoothAtlas S) (hk : K.base = schemeStackSmoothAtlas S)
    (U : RelativeDmCotangentPresentationMap J G (𝟙 St[X]) h
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)))
    (P : RelativeDmCotangentPresentationMap G F τ (𝟙 St[B]) c)
    (A : RelativeDmCotangentPresentationMap J K τ (𝟙 _) w)
    (ht : ∃ T : RelativeDmCotangentPresentation τ, T.base = J.source ∧ T.source = K.source ∧
        HEq T.chartMap A.sourceMap ∧ HEq T.chartComm A.sourceComm) :
    ∃ (F' : RelativeDmCotangentPresentation f)
      (P' : RelativeDmCotangentPresentationMap G F' τ (𝟙 St[B]) c)
      (R : RelativeDmCotangentPresentationMap K F' (𝟙 St[Y]) h
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (f.vcomp h))),
      F'.base = F.base ∧ HEq P'.baseMap P.baseMap ∧ HEq P'.baseComm P.baseComm ∧
      HEq (P'.comp U) (R.comp A) := by
  obtain ⟨⟨b,t,l,e,co⟩,hb,ht,hl,he⟩ := ht
  change b = J.source at hb
  change t = K.source at ht
  subst b t
  have hl' : l = A.sourceMap := eq_of_heq hl
  subst l
  have he' : e = A.sourceComm := eq_of_heq he
  subst e
  let T : RelativeDmCotangentPresentation τ := ⟨J.source,K.source,A.sourceMap,A.sourceComm,co⟩
  let E := (Bicategory.associator (B := SchPseudofunctor.{0}) (sm(P.sourceMap)) (sm(U.sourceMap)) J.source.map) ≪≫
    (sm(P.sourceMap) ◁ᵢ (U.sourceComm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) G.source.map))) ≪≫ P.sourceComm
  obtain ⟨V,v,k,hv,hs,x,y,hxy⟩ := bigJFixed_ground_refine T F.source.map
    (sm(P.sourceMap) ≫ sm(U.sourceMap)) E
  obtain ⟨⟨B',⟨W,m,ms,mu⟩,q,i,o⟩,P',hb',hw,hm,_,hp,hc,hr,hd⟩ :=
    P.exists_precomp v hv hs
  change W = V at hw
  subst W
  have hm' : m = sm(v) ≫ F.source.map := eq_of_heq hm
  subst m
  let F' : RelativeDmCotangentPresentation f := ⟨B',⟨V,sm(v) ≫ F.source.map,ms,mu⟩,q,i,o⟩
  obtain ⟨L⟩ := exists_presentationMap_to_scheme f h F' K hk k x
  obtain ⟨R,_,hr',hd'⟩ := bigJFixed_ground_map (A := K) (I := F') (τ := 𝟙 St[Y]) (h := h)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (f.vcomp h)) hk k
    (x ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) F'.source.map).symm) L.baseMap L.baseComm
  refine ⟨F',P',R,hb',hp,hc,?_⟩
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
    change p₂ = k at hr'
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
    simpa only [Iso.trans_assoc] using H
end HodgeAtoms.Stack
