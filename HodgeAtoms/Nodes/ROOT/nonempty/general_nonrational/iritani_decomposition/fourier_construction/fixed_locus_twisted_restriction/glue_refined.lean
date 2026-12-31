module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.refined_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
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

/-- Descent on affine tests with overlap compatibility checked after
an étale refinement at each point. -/
theorem bigJFixed_glue_refined {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (L M : Mod[Q]) {I : Type*} (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (e : ∀ i, (P(E[t i,hQ,DM[T i]])).obj L ≅ (P(E[t i,hQ,DM[T i]])).obj M) :
    let r := fun i {U : Scheme.{0}} (f : U ⟶ T i) =>
      let u : StackInGroupoids.Hom (schemeStack U) (schemeStack (T i)) := HodgeAtoms.schemeStackMap f
      let c := etaleModuleCompIso (t i) u hQ DM[T i] DM[U]
      c.app L ≪≫ (P(E[u,DM[T i],DM[U]])).mapIso (e i) ≪≫ (c.app M).symm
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
        r i (v ≫ f) ≪≫ (etaleModuleTwoIso β hQ DM[Spec A]).app M =
          (etaleModuleTwoIso β hQ DM[Spec A]).app L ≪≫ r j (v ≫ g)) →
      Nonempty (L ≅ M) := by
  intro r h
  suffices H : ∃ E : L ≅ M, ∀ i, (P(E[t i,hQ,DM[T i]])).mapIso E = e i from ⟨H.choose⟩
  refine bigJFixed_glue_affine hQ L M T t ht hcov e ?_
  intro i j R f g hf hg α
  apply Iso.ext
  apply bigJFixed_etale_ext
  intro x
  obtain ⟨A,v,y,hv,hy,β,H⟩ := h i j R f g hf hg α x
  refine ⟨Spec A,v,y,hv,hy,?_⟩
  exact bigJFixed_refined_eq hQ DM[T i] DM[T j] DM[Spec R] DM[Spec A] (t i) (t j)
    (schemeStackMap f) (schemeStackMap g) α (schemeStackMap v) _ _
    (schemeStackMap_comp_eq v f) (schemeStackMap_comp_eq v g) β H.1 L M (e i) (e j) H.2
end HodgeAtoms
