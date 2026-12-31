module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.surviving_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal
public section

set_option autoImplicit false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))


local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false in
/-- The projected cut triangle retains a single connecting morphism
equivariant for all actions preserving the pieces and the node. -/
theorem bigJFixed_cut_boundary {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) (hc : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c)
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (hn : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H) 
    (hQ : IsSeparatedDMFiniteType Q)
    (Ω : DifferentialStackModules (schemeStack Y.scheme))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y.scheme]) Ω) :
    let f := maps(T,q.left,g.left,γ.left,c)
    let f₁ := maps(T₁,q.left,x.left,a₁.left,e₁)
    let f₂ := maps(T₂,q.left,y.left,a₂.left,e₂)
    let t := x.left.vcomp value(Y,n₁,β₁,i₁)
    let π := pulledCurves γ.left T.q
    let πL := pulledCurves a₁.left T₁.q
    let πR := pulledCurves a₂.left T₂.q
    let U := twoFibreProductStack q.left π
    let L := twoFibreProductStack q.left πL
    let V := twoFibreProductStack q.left πR
    let π₀ : StackInGroupoids.Hom U Q.X := fst(q.left,π)
    let π₁ : StackInGroupoids.Hom L Q.X := fst(q.left,πL)
    let π₂ : StackInGroupoids.Hom V Q.X := fst(q.left,πR)
    let Z := complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω)
    ∃ (hU : IsDeligneMumford U) (hL : IsDeligneMumford L) (hV : IsDeligneMumford V)
    (εL : Cell(twoFibreProductStack q.left (pulledCurves a₁.left T₁.q), schemeStack Y.scheme;
      (pulledCurvePiece q.left N.l N.overL).vcomp f, f₁))
    (εR : Cell(twoFibreProductStack q.left (pulledCurves a₂.left T₂.q), schemeStack Y.scheme;
      (pulledCurvePiece q.left N.r N.overR).vcomp f, f₂))
    (ηL : Cell(Q.X, schemeStack Y.scheme; (pulledCurveSection q.left N.s N.sectionL).vcomp f₁, t))
    (ηR : Cell(Q.X, schemeStack Y.scheme; (pulledCurveSection q.left N.t N.sectionR).vcomp f₂, t)),
    let r := pulledCurvePiece q.left N.l N.overL
    let r' := pulledCurvePiece q.left N.r N.overR
    let d := pulledCurvePiece_over q.left N.l N.overL
    let d' := pulledCurvePiece_over q.left N.r N.overR
    let a := biprod.lift
      (mapRestriction hQ.1 hU hL (SDM Y.scheme) π₀ f r d εL Z)
      (mapRestriction hQ.1 hU hV (SDM Y.scheme) π₀ f r' d' εR Z)
    let z₁ := mapValue hQ.1 hL (SDM Y.scheme) π₁ f₁ (pulledCurveSection q.left N.s N.sectionL)
      (pulledCurveSection_over q.left N.s N.sectionL) ηL Z
    let z₂ := mapValue hQ.1 hV (SDM Y.scheme) π₂ f₂ (pulledCurveSection q.left N.t N.sectionR)
      (pulledCurveSection_over q.left N.t N.sectionR) ηR Z
    ∃ δ : (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z ⟶
      ((R*(π₀,hQ.1,hU)).obj ((dmStackDerivedPullback f (SDM Y.scheme) hU).obj Z))⟦(1 : ℤ)⟧,
      Triangle.mk a (biprod.desc z₁ (-z₂)) δ ∈ distTriang _ ∧
      (∀ (k₀ : StackInGroupoids.Hom U U) (c₀ : Cell(U,Q.X; π₀,k₀.vcomp π₀))
        (n : Cell(Q.X,U; (pulledCurveSection q.left N.s N.sectionL).vcomp r,((pulledCurveSection q.left N.s N.sectionL).vcomp r).vcomp k₀)),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π₀ ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) ((pulledCurveSection q.left N.s N.sectionL).vcomp r) k₀ π₀ =
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ((pulledCurveSection q.left N.s N.sectionL).vcomp r) c₀ →
      ∀ (kL : StackInGroupoids.Hom L L) (kR : StackInGroupoids.Hom V V)
        (_ : Cell(L,U; r.vcomp k₀,kL.vcomp r)) (_ : Cell(V,U; r'.vcomp k₀,kR.vcomp r'))
        {G₀ : StackInGroupoids.Hom U (schemeStack Y.scheme)} (ε : Cell(U,schemeStack Y.scheme; k₀.vcomp f,G₀))
        (χ : (dmStackDerivedPullback G₀ (SDM Y.scheme) hU).obj Z ⟶ (dmStackDerivedPullback f (SDM Y.scheme) hU).obj Z)
        (b : (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z),
      bigJFixed_section_coefficient hU hQ.1 (SDM Y.scheme) f k₀ ε ((pulledCurveSection q.left N.s N.sectionL).vcomp r) n
        (Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q.left N.s N.sectionL) r f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pulledCurveSection q.left N.s N.sectionL) εL ≪≫ ηL) Z χ b →
        δ ≫ (mapRestriction hQ.1 hU hU (SDM Y.scheme) π₀ f k₀ c₀ ε Z ≫ (R*(π₀,hQ.1,hU)).map χ)⟦(1 : ℤ)⟧' =
          b ≫ δ) ∧
      (∀ (s : StackInGroupoids.Hom Q.X L)
        (cs : Cell(Q.X,Q.X; Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor, s.vcomp π₁))
        {u : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)} (η : Cell(Q.X,schemeStack Y.scheme; s.vcomp f₁,u)),
        a ≫ biprod.fst ≫ mapValue hQ.1 hL (SDM Y.scheme) π₁ f₁ s cs η Z =
          mapValue hQ.1 hU (SDM Y.scheme) π₀ f (s.vcomp r)
            (cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s d ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) s r π₀).symm)
            (Bicategory.associator (B := SchPseudofunctor.{0}) s r f ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s εL ≪≫ η) Z) ∧
      (∀ (s : StackInGroupoids.Hom Q.X V)
        (cs : Cell(Q.X,Q.X; Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor, s.vcomp π₂))
        {u : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)} (η : Cell(Q.X,schemeStack Y.scheme; s.vcomp f₂,u)),
        a ≫ biprod.snd ≫ mapValue hQ.1 hV (SDM Y.scheme) π₂ f₂ s cs η Z =
          mapValue hQ.1 hU (SDM Y.scheme) π₀ f (s.vcomp r')
            (cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s d' ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) s r' π₀).symm)
            (Bicategory.associator (B := SchPseudofunctor.{0}) s r' f ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s εR ≪≫ η) Z) := by
  intro f f₁ f₂ t π πL πR U L V π₀ π₁ π₂ Z
  obtain ⟨hU,_⟩ := T.pulled_isProperNodalFamily hQ q g γ c
  obtain ⟨hL,_⟩ := T₁.pulled_isProperNodalFamily hQ q x a₁ e₁
  obtain ⟨hV,_⟩ := T₂.pulled_isProperNodalFamily hQ q y a₂ e₂
  obtain ⟨⟨εL⟩,⟨εR⟩,⟨ηL⟩,⟨ηR⟩⟩ := bigJFixed_cut_maps μ μ₁ μ₂ G H e₁ e₂ c hc N hn
  obtain ⟨δ,hδ,hact⟩ := bigJFixed_relative_boundary N hQ.1 hU f hL hV εL εR ηL ηR Ω hΩ
  refine ⟨hU,hL,hV,εL,εR,ηL,ηR,δ,hδ,hact,?_,?_⟩
  · intro s cs u η
    rw [biprod.lift_fst_assoc]
    exact bigJFixed_restrictedValue (SDM Y.scheme) hQ.1 hU hL π₀ f _ s _ εL cs η Z
  · intro s cs u η
    rw [biprod.lift_snd_assoc]
    exact bigJFixed_restrictedValue (SDM Y.scheme) hQ.1 hU hV π₀ f _ s _ εR cs η Z

end HodgeAtoms.Stack
