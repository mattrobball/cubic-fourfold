module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_refined
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cancel_frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_unit
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

local notation "sm(" f ";" X "," Y ")" => (id (α := StackInGroupoids.toSchPseudofunctor (schemeStack X) ⟶
  StackInGroupoids.toSchPseudofunctor (schemeStack Y)) (schemeStackMap f))

open scoped MonoidalCategory
open CategoryTheory.Functor.Monoidal
attribute [local irreducible] modulePullbackMonoidal

/-- Two lines with matching normalized frame transitions on pointwise
refinements of all affine overlaps are isomorphic. -/
theorem bigJFixed_frame_glue {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (L M : Mod[Q]) {I : Type*} (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (e : ∀ i, 𝟙_ Mod[schemeStack (T i)] ≅ (P(E[t i,hQ,DM[T i]])).obj L)
    (b : ∀ i, 𝟙_ Mod[schemeStack (T i)] ≅ (P(E[t i,hQ,DM[T i]])).obj M) :
    (∀ i j (R : CommRingCat.{0}) (f : Spec R ⟶ T i) (g : Spec R ⟶ T j), Etale f → Etale g →
      ∀ α : Cell(schemeStack (Spec R),Q;(schemeStackMap f).vcomp (t i),(schemeStackMap g).vcomp (t j)),
      ∀ x : Spec R, ∃ (A : CommRingCat.{0}) (v : Spec A ⟶ Spec R) (y : Spec A),
        Etale v ∧ v y = x ∧
        ∃ β : Cell(schemeStack (Spec A),Q;(schemeStackMap (v ≫ f)).vcomp (t i),
          (schemeStackMap (v ≫ g)).vcomp (t j)),
        let l := fun (m : I) (a : Spec R ⟶ T m) =>
          let b : (schemeStack (T m)).toSchPseudofunctor ⟶ Q.toSchPseudofunctor := t m
          eqToIso (congrArg (fun z : (schemeStack (Spec A)).toSchPseudofunctor ⟶
            (schemeStack (T m)).toSchPseudofunctor => z ≫ b) (schemeStackMap_comp_eq v a)) ≪≫
            (α_ sm(v;Spec A,Spec R) sm(a;Spec R,T m) b)
        β ≪≫ l j g = l i f ≪≫ Bicategory.whiskerLeftIso sm(v;Spec A,Spec R) α ∧
        let F := E[schemeStackMap (v ≫ f),DM[T i],DM[Spec A]]
        let G := E[schemeStackMap (v ≫ g),DM[T j],DM[Spec A]]
        let P₁ := modulePullback.{1} _ _ F
        let P₂ := modulePullback.{1} _ _ G
        letI := modulePullbackMonoidal _ _ F
        letI := modulePullbackMonoidal _ _ G
        let c₁ := etaleModuleCompIso (t i) (schemeStackMap (v ≫ f)) hQ DM[T i] DM[Spec A]
        let c₂ := etaleModuleCompIso (t j) (schemeStackMap (v ≫ g)) hQ DM[T j] DM[Spec A]
        let m := etaleModuleTwoIso β hQ DM[Spec A]
        ∃ d : 𝟙_ Mod[schemeStack (Spec A)] ⟶ 𝟙_ _,
          (εIso P₂).hom ≫ P₂.map (e j).hom = d ≫ (εIso P₁).hom ≫ P₁.map (e i).hom ≫
            c₁.inv.app L ≫ m.hom.app L ≫ c₂.hom.app L ∧
          (εIso P₂ ≪≫ P₂.mapIso (b j) ≪≫ (c₂.app M).symm).hom =
            d ≫ (εIso P₁ ≪≫ P₁.mapIso (b i) ≪≫ (c₁.app M).symm).hom ≫ m.hom.app M) →
      Nonempty (L ≅ M) := by
  intro h
  refine bigJFixed_glue_refined hQ L M T t ht hcov (fun i => (e i).symm ≪≫ b i) ?_
  intro i j R f g hf hg α x
  obtain ⟨A,v,y,hv,hy,β,H⟩ := h i j R f g hf hg α x
  refine ⟨A,v,y,hv,hy,β,H.1,?_⟩
  let d := H.2.choose
  have hd := H.2.choose_spec
  let F := E[schemeStackMap (v ≫ f),DM[T i],DM[Spec A]]
  let G := E[schemeStackMap (v ≫ g),DM[T j],DM[Spec A]]
  let P₁ := modulePullback.{1} _ _ F
  let P₂ := modulePullback.{1} _ _ G
  let := modulePullbackMonoidal _ _ F
  let := modulePullbackMonoidal _ _ G
  let c₁ := etaleModuleCompIso (t i) (schemeStackMap (v ≫ f)) hQ DM[T i] DM[Spec A]
  let c₂ := etaleModuleCompIso (t j) (schemeStackMap (v ≫ g)) hQ DM[T j] DM[Spec A]
  let m := etaleModuleTwoIso β hQ DM[Spec A]
  exact bigJFixed_cancel_frames P₁ P₂ (εIso P₁) (εIso P₂) (e i) (b i) (e j) (b j)
    (c₁.app L) (c₁.app M) (c₂.app L) (c₂.app M) (m.app L) (m.app M) d hd.1 hd.2
end HodgeAtoms
