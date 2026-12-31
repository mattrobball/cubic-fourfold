module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_frames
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
theorem bigJFixed_section_glue {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (L M : Mod[Q]) {I : Type*} (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (e : ∀ i, 𝟙_ Mod[schemeStack (T i)] ≅ (P(E[t i,hQ,DM[T i]])).obj L)
    :
    let V := fun i => (⟨AlgSpace.ofScheme.obj (T i),t i,ht i⟩ :
      AlgebraicSpaceEtaleObject Q.toSchPseudofunctor)
    ∀ s : ∀ i, M.val.obj (op (V i)),
    (∀ i D (a : D ⟶ V i), Function.Bijective (fun r :
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)).obj.obj (op D) =>
        r • M.val.map a.op (s i))) →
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
          ∃ (u : A) (hw : IsRepresentableWith (HoldsViaSome @Etale)
            ((schemeStackMap (v ≫ f)).vcomp (t i))),
            let W : AlgebraicSpaceEtaleObject (schemeStack (Spec A)).toSchPseudofunctor :=
              ⟨AlgSpace.ofScheme.obj (Spec A),𝟙 (schemeStack (Spec A)).toSchPseudofunctor,
                isRepresentableWith_strongTrans_id (U := Spec A) (P := @Etale) (fun _ => inferInstance)⟩
            let w := (schemeStackMap (v ≫ f)).vcomp (t i)
            let D : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor :=
              ⟨AlgSpace.ofScheme.obj (Spec A),w,hw⟩
            let a : D ⟶ V i := ⟨⟨yoneda.map (v ≫ f)⟩,@Iso.refl _ Pseudofunctor.StrongTrans.homCategory w⟩
            let a' : D ⟶ V j := ⟨⟨yoneda.map (v ≫ g)⟩,β⟩
            let z := (representedGlobalSectionsEvaluation (Spec A)).symm ((Scheme.ΓSpecIso A).inv u)
            d.val.app (op W) (1 : Oet[schemeStack (Spec A)].obj.obj (op W)) =
              chartRingSection (schemeStack (Spec A)) W z ∧
            M.val.restrictₛₗ a'.op (s j) = chartRingSection Q D z • M.val.restrictₛₗ a.op (s i)) →
      Nonempty (L ≅ M) := by
  intro V s hs h
  have B := bigJFixed_scheme_frames hQ M T t ht s hs
  refine bigJFixed_frame_glue hQ L M T t ht hcov e B.choose ?_
  intro i j R f g hf hg α x
  obtain ⟨A,v,y,hv,hy,β,H⟩ := h i j R f g hf hg α x
  refine ⟨A,v,y,hv,hy,β,H.1,?_⟩
  let d := H.2.choose
  have hd := H.2.choose_spec
  let u := hd.2.choose
  let hw := hd.2.choose_spec.choose
  have he := hd.2.choose_spec.choose_spec
  exact ⟨d,hd.1,B.choose_spec i j A (v ≫ f) (v ≫ g) hw β u d he.1 he.2⟩
end HodgeAtoms
