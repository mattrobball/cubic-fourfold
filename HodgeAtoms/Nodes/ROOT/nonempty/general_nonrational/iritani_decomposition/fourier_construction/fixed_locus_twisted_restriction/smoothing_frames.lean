module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_family
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open CategoryTheory.Functor.Monoidal
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))
local notation "Oet[" X "]" => structureSheafCommRing (St[X])
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory (F := St[Y]) (G := St[X])) f g

set_option cleanup.letToHave false in
seal Sheaf.modulePullback modulePullbackMonoidal structureSheafCommRing inducedEtaleRingedToposMorphism in
/-- The relative smoothing module has normalized frames on a marked
affine cover. On refinements of overlaps the frame transition is the
mixed coefficient of a pointed étale coordinate change. -/
theorem bigJFixed_smoothing_frames {C M : StackOver Ground} {π : StackOver.Hom C M}
    (U : GWSmoothingAmbient π)
    (E : RelativeDmCotangentPresentation (U.inc.left.vcomp U.family.left))
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q) (z : StackInGroupoids.Hom Q U.nodes.X) :
    let L := (DerivedCategory.homologyFunctor _ (-1)).obj
      (E.cotangentObject U.nodesDM.1 U.baseDM.1.isAlgebraicStack)
    let J := (P(E[z,U.nodesDM.1,hQ])).obj L
    ∃ (I : Type) (B : I → CommRingCat.{0})
      (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (B i))) Q)
      (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i)),
      (etaleTopology Q.toSchPseudofunctor).CoversTop
        (fun i => ⟨AlgSpace.ofScheme.obj (Spec (B i)), t i, ht i⟩) ∧
    ∃ (H : ∀ i, BigJFixedMarkedChart U z (t i))
      (e : ∀ i, 𝟙_ Mod[schemeStack (Spec (B i))] ≅ (P(E[t i,hQ,DM[Spec (B i)]])).obj J),
    let T := fun i => Spec (B i)
    ∀ i j (R : CommRingCat.{0}) (f : Spec R ⟶ T i) (g : Spec R ⟶ T j), Etale f → Etale g →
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
        ∃ (D : CommRingCat.{0}) (_ : Algebra A D) (τ : D →ₐ[A] A)
          (m₁ : (H i).B →+* D) (m₂ : (H j).B →+* D) (a b c d : D),
        let _ := (H i).alg
        let _ := (H j).alg
        let h₁ := Spec.map (CommRingCat.ofHom m₁)
        let h₂ := Spec.map (CommRingCat.ofHom m₂)
        let r := Spec.algebraMap A D
        Etale h₁ ∧ Etale h₂ ∧ (h₁ ≫ (H i).k) ≫ (H i).s = r ≫ v ≫ f ∧
          (h₂ ≫ (H j).k) ≫ (H j).s = r ≫ v ≫ g ∧
          Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ h₁ = (v ≫ f) ≫ Spec.map (CommRingCat.ofHom (H i).σ.toRingHom) ∧
          Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ h₂ = (v ≫ g) ≫ Spec.map (CommRingCat.ofHom (H j).σ.toRingHom) ∧
          m₂ (H j).x = a*m₁ (H i).x + b*m₁ (H i).y ∧
          m₂ (H j).y = c*m₁ (H i).x + d*m₁ (H i).y ∧ τ (a*c) = 0 ∧ τ (b*d) = 0 ∧
        let F := E[schemeStackMap (v ≫ f),DM[T i],DM[Spec A]]
        let G := E[schemeStackMap (v ≫ g),DM[T j],DM[Spec A]]
        let P₁ := modulePullback.{1} _ _ F
        let P₂ := modulePullback.{1} _ _ G
        letI := modulePullbackMonoidal _ _ F
        letI := modulePullbackMonoidal _ _ G
        let c₁ := etaleModuleCompIso (t i) (schemeStackMap (v ≫ f)) hQ DM[T i] DM[Spec A]
        let c₂ := etaleModuleCompIso (t j) (schemeStackMap (v ≫ g)) hQ DM[T j] DM[Spec A]
        let m := etaleModuleTwoIso β hQ DM[Spec A]
        (∃ δ : 𝟙_ Mod[schemeStack (Spec A)] ⟶ 𝟙_ _,
          (εIso P₂).hom ≫ P₂.map (e j).hom = δ ≫ (εIso P₁).hom ≫ P₁.map (e i).hom ≫
            c₁.inv.app J ≫ m.hom.app J ≫ c₂.hom.app J ∧
            let u := τ (a*d+b*c)
            let W : AlgebraicSpaceEtaleObject (schemeStack (Spec A)).toSchPseudofunctor :=
              ⟨AlgSpace.ofScheme.obj (Spec A),𝟙 (schemeStack (Spec A)).toSchPseudofunctor,
                isRepresentableWith_strongTrans_id (U := Spec A) (P := @Etale) (fun _ => inferInstance)⟩
            let z := (representedGlobalSectionsEvaluation (Spec A)).symm ((Scheme.ΓSpecIso A).inv u)
            δ.val.app (op W) (1 : Oet[schemeStack (Spec A)].obj.obj (op W)) =
              chartRingSection (schemeStack (Spec A)) W z) ∧
            let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec D)⟩
            let x : St[schemeStack (Spec A)].obj V := ⟨⟨Spec.algebraMap A D⟩⟩
            let X₁ : St[schemeStack (H i).D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom m₁) ≫ (H i).k⟩⟩
            let X₂ : St[schemeStack (H j).D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom m₂) ≫ (H j).k⟩⟩
            let x₁ : St[schemeStack (Spec (B i))].obj V := ⟨⟨Spec.algebraMap A D ≫ v ≫ f⟩⟩
            let x₂ : St[schemeStack (Spec (B j))].obj V := ⟨⟨Spec.algebraMap A D ≫ v ≫ g⟩⟩
            ∃ b : fib[U.chart.toCurve,V].obj (fib[schemeStackMap (H i).d,V].obj X₁) ⟶
              fib[U.chart.toCurve,V].obj (fib[schemeStackMap (H j).d,V].obj X₂),
            ∀ (r₁ : fib[schemeStackMap (H i).s,V].obj X₁ ⟶ x₁) (r₂ : fib[schemeStackMap (H j).s,V].obj X₂ ⟶ x₂),
              cellAt (H i).χ.hom V X₁ ≫
                fib[U.family.left,V].map (fib[U.inc.left,V].map (fib[U.toNodes,V].map (fib[schemeStackMap (H i).a,V].map r₁))) ≫
                fib[U.family.left,V].map (fib[U.inc.left,V].map (cellAt (H i).ζ.hom V x₁) ≫
                  fib[U.inc.left,V].map (fib[z,V].map (cellAt β.hom V x))) =
              fib[U.family.left,V].map b ≫ cellAt (H j).χ.hom V X₂ ≫
                fib[U.family.left,V].map (fib[U.inc.left,V].map (fib[U.toNodes,V].map (fib[schemeStackMap (H j).a,V].map r₂))) ≫
                fib[U.family.left,V].map (fib[U.inc.left,V].map (cellAt (H j).ζ.hom V x₂)) := by
  intro L J
  have hK := (bigJFixed_smoothing_degree U E).2
  obtain ⟨c,e,hc,I,B,t,ht,cov,H,D,O,⟨w⟩⟩ := bigJFixed_smoothing_family (A := U) E hK hQ z
  let fr := fun i => bigJFixed_origin_trivialization U.nodesDM.1 hQ
    (pullback (D i).g U.inclusion) (B i)
    (sm(pullback.snd (D i).g U.inclusion;pullback (D i).g U.inclusion,U.locus) ≫
      (id (α := St[schemeStack U.locus] ⟶ St[U.nodes.X]) U.toNodes))
    z (D i).a (t i) (O i).ν L (w i).f
  refine ⟨I,B,t,ht,cov,H,fr,?_⟩
  intro T i j R f g hf hg α x
  exact bigJFixed_smoothing_overlap E hK hQ (O i) (O j) (w i) (w j) hc f g α x
end HodgeAtoms.Stack
