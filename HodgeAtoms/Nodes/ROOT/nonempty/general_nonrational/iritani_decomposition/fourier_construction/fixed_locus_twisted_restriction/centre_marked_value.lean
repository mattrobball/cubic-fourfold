module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_law.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_pulled
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_eval_explicit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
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
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
local notation "transport(" p "," q "," η ")" =>
  pulledCurveBaseMap p I(q) η
local notation "over(" p "," r "," q "," η ")" =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) r).symm ≪≫ (pulledCurveBaseMap_over p I(q) η).symm

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y : SmoothProjectiveComplexVariety} (Z : D[schemeStack Y.scheme])
  {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
  (hW : IsDeligneMumford GP(J,Y))
  (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
  (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
    (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z)
  {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
  (x₂ : StackOver.Hom Q M(F,m,β)) (i : F.over ⟶ Y.over)
  (E₂ : D[Q.X]) (a₂ : E₂ ⟶ E₂)
  (v₂ : ∀ (j : Fin m) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x₂.left.vcomp (value(F,m,β,j).vcomp (schemeStackMap i.left)), t) →
      (E₂ ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))

/-- An action of a point on a fixed map lifts to every family over it, with any two presentations of
the value of the family. -/
theorem bigJFixed_node_lift {S : Scheme.{0}} {W T J V : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T)
    (hV : IsDeligneMumford V) (p a : StackInGroupoids.Hom T (schemeStack S))
    (group : StackInGroupoids.Hom T J) (point : StackInGroupoids.Hom W J) (K : D[schemeStack S])
    (α : (dmStackDerivedPullback a hS hT).obj K ⟶ (dmStackDerivedPullback p hS hT).obj K)
    (t : StackInGroupoids.Hom W (schemeStack S))
    (b : (dmStackDerivedPullback t hS hW).obj K ⟶ (dmStackDerivedPullback t hS hW).obj K)
    (hb : bigJFixed_node_action hW hS hT p a group point K α t b)
    (f : StackInGroupoids.Hom V W) (point' : StackInGroupoids.Hom V J)
    (hp : Cell(V,J;f.vcomp point,point')) (G G' : StackInGroupoids.Hom V (schemeStack S))
    (hG : Cell(V,schemeStack S;f.vcomp t,G)) (hG' : Cell(V,schemeStack S;f.vcomp t,G')) :
    ∃ (j : StackInGroupoids.Hom V T) (u : Cell(V,schemeStack S;j.vcomp p,G))
      (v : Cell(V,schemeStack S;j.vcomp a,G'))
      (χ : (dmStackDerivedPullback G' hS hV).obj K ⟶ (dmStackDerivedPullback G hS hV).obj K),
      Nonempty Cell(V,J;j.vcomp group,point') ∧ bigJFixed_target_coefficient hS hT hV p a j u v K α χ := by
  obtain ⟨j,u,v,⟨g⟩,-⟩ := (bigJFixed_node_action_iff ..).mp hb
  exact ⟨f.vcomp j,
    Bicategory.associator (B := SchPseudofunctor.{0}) f j p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f u ≪≫ hG,
    Bicategory.associator (B := SchPseudofunctor.{0}) f j a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f v ≪≫ hG',_,
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) f j group ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f g ≪≫ hp⟩,
    (bigJFixed_target_coefficient_iff ..).mpr rfl⟩

section curve
omit x₂ E₂ a₂ v₂ in
/-- The values of the universal map of a prestable theory over the base are those of its family. -/
theorem bigJFixed_family_ground (P : PrestableTheory F m β) :
    Nonempty (Cell(twoFibreProductStack P.p P.q,schemeStack base;
      P.theory.F.vcomp (schemeStackMap F.structureMap),
      (fst(P.p,P.q) : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) M(F,m,β).X).vcomp
        M(F,m,β).toBase)) := by
  let πM : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) M(F,m,β).X := fst(P.p,P.q)
  let ρ : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) P.C := TauCeti.Stack.twoFiberProduct.snd P.p P.q
  obtain ⟨eq⟩ := P.theory.valid.2.1
  obtain ⟨ep⟩ := P.theory.valid.2.2.1
  exact ⟨P.theory.eF ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ρ eq.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) ρ P.q P.theory.b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm P.p P.q).symm P.theory.b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) πM P.p P.theory.b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) πM ep⟩

variable
    (P : PrestableTheory F m β)
    (e₂ : E₂ ≅ (dmStackDerivedPullback x₂.left P.theory.hM hQ.1).obj
      ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback (P.theory.F.vcomp (schemeStackMap i.left))
          (SDM Y.scheme) P.theory.hU).obj Z)))

/-- **The central orbit on a pulled curve.** If the point of the group fixes the target of the
centre, the section law of the centre gives the action of the coefficient on every pulled curve,
for the trivial loop. -/
theorem bigJFixed_centre_curve_action
    (law : bigJFixed_single_law hQ Z pt hW act α x₂ P i E₂ a₂ e₂)
    (l : (dmStackDerivedPullback (schemeStackMap i.left) (SDM Y.scheme) (SDM F.scheme)).obj Z ⟶
      (dmStackDerivedPullback (schemeStackMap i.left) (SDM Y.scheme) (SDM F.scheme)).obj Z)
    (hl : bigJFixed_node_action (SDM F.scheme) (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase)
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) Z α (schemeStackMap i.left) l)
    {D : StackInGroupoids.{0}} (q : StackInGroupoids.Hom Q.X D) (γ : StackInGroupoids.Hom D P.B)
    (c : Cell(Q.X,P.B;x₂.left.vcomp P.p,q.vcomp γ)) :
    let π := pulledCurves γ P.q
    let π₀ : StackInGroupoids.Hom (twoFibreProductStack q π) Q.X := fst(q,π)
    let ι := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory q).symm
    ∀ hU : IsDeligneMumford (twoFibreProductStack q π),
      bigJFixed_curve_action P.theory.hU P.theory.hM hU hQ.1 (SDM Y.scheme) hW pr[J,Y] act
        (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α
        (fst(P.p,P.q) : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) M(F,m,β).X)
        (P.theory.F.vcomp (schemeStackMap i.left)) (pulledFamilyMap P.p P.q q x₂.left γ c) π₀ x₂.left
        transport(π,Q.X,ι) over(π,π₀,Q.X,ι) E₂ e₂ a₂ := by
  intro π π₀ ι hU
  obtain ⟨sq⟩ := pulledFamilyMap_cartesian P.p P.q q x₂.left γ c
  obtain ⟨h,hh⟩ := bigJFixed_single_identity q π
  let r₀ := pulledFamilyMap P.p P.q q x₂.left γ c
  let F₂ := P.theory.F.vcomp (schemeStackMap i.left)
  let f₀ : StackInGroupoids.Hom (twoFibreProductStack q π) (schemeStack F.scheme) := r₀.vcomp P.theory.F
  let k₀ := transport(π,Q.X,ι)
  let ii : StackInGroupoids.Hom (schemeStack F.scheme) (schemeStack Y.scheme) := schemeStackMap i.left
  let pp : StackInGroupoids.Hom (schemeStack base) (schemeStack J.left) := schemeStackMap pt.left
  let πM : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) M(F,m,β).X := fst(P.p,P.q)
  obtain ⟨hF⟩ := bigJFixed_family_ground P
  have hx : x₂.left.vcomp M(F,m,β).toBase = Q.toBase := Over.w x₂
  have hB : Cell(_,schemeStack base;f₀.vcomp (schemeStackMap F.structureMap),π₀.vcomp Q.toBase) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) r₀ P.theory.F (schemeStackMap F.structureMap) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r₀ hF ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) r₀ πM M(F,m,β).toBase).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (cartesianSquareCell sq) M(F,m,β).toBase ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) π₀ x₂.left M(F,m,β).toBase ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) π₀ (eqToIso hx)
  obtain ⟨j,u,v,χ,g,hχ⟩ := bigJFixed_node_lift (SDM F.scheme) (SDM Y.scheme) hW hU _ _ _ _ Z α _ l hl
    f₀ (π₀.vcomp (Q.toBase.vcomp pp))
    ((Bicategory.associator (B := SchPseudofunctor.{0}) f₀ (schemeStackMap F.structureMap) pp).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hB pp ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) π₀ Q.toBase pp)
    (r₀.vcomp F₂) ((k₀.vcomp r₀).vcomp F₂)
    (Bicategory.associator (B := SchPseudofunctor.{0}) r₀ P.theory.F ii)
    (Bicategory.associator (B := SchPseudofunctor.{0}) r₀ P.theory.F ii ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) r₀).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h.symm r₀) F₂)
  have fin := (bigJFixed_single_law_iff ..).mp law hU π₀ r₀ sq k₀ over(π,π₀,Q.X,ι) h hh j u v χ g hχ
  exact (bigJFixed_curve_action_iff ..).mpr ⟨sq,j,u,v,χ,g,hχ,fin⟩

end curve

set_option cleanup.letToHave false
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism

/-- **The values of the centre at its marks are equivariant.** If the point of the group fixes the
target of the centre, the section operator of a central orbit and the node operator at a mark
commute with the evaluation at that mark. -/
theorem bigJFixed_centre_marked_value (hZ : IsBundleComplex Z)
    (cent : bigJFixed_centre_orbit hQ Z pt hW act α i x₂ E₂ a₂ v₂)
    (l : (dmStackDerivedPullback (schemeStackMap i.left) (SDM Y.scheme) (SDM F.scheme)).obj Z ⟶
      (dmStackDerivedPullback (schemeStackMap i.left) (SDM Y.scheme) (SDM F.scheme)).obj Z)
    (hl : bigJFixed_node_action (SDM F.scheme) (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase)
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) Z α (schemeStackMap i.left) l)
    (j : Fin m) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (ζ : Cell(Q.X,schemeStack Y.scheme;x₂.left.vcomp ev(F,m,β,i,j),t))
    (b : (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z ⟶
      (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z)
    (hb : bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α t b) :
    a₂ ≫ v₂ j t ζ = v₂ j t ζ ≫ b := by
  obtain ⟨P,μ,e₂,hw,law⟩ := (bigJFixed_centre_orbit_iff ..).mp cent
  have hf : M(F,m,β).toBase = P.p.vcomp P.theory.b := (Over.w P.map).symm
  let p : StackOver.Hom M(F,m,β) P.base := Over.homMk P.p hf.symm
  let q : StackOver.Hom Q P.base := Over.homMk (x₂.left.vcomp P.p) (Over.w (x₂ ≫ p))
  let γ : StackOver.Hom P.base P.base := Over.homMk I(P.B) (Category.id_comp (obj := StackInGroupoids.{0}) P.theory.b)
  let c := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (x₂.left.vcomp P.p)).symm
  obtain ⟨hU,_⟩ := P.pulled_isProperNodalFamily hQ q x₂ γ c
  obtain ⟨sq,i',u,v',χ,⟨hi⟩,hχ,hm⟩ := (bigJFixed_curve_action_iff ..).mp
    (bigJFixed_centre_curve_action hQ Z pt hW act α x₂ i E₂ a₂ P e₂ law l hl q.left γ.left c hU)
  obtain ⟨r,d,hr⟩ := bigJFixed_prestable_section μ.toCurveStackModel j
  let s := pulledCurveSection γ.left r d
  let e := pulledCurveSection_over γ.left r d
  have hs := bigJFixed_model_pulled x₂ P μ q γ c j s e (by
    intro S x
    apply (bigJFixed_mark_plain _ _ j).mpr
    exact hr γ.left S _ ((γ.left.app ⟨op S⟩).toFunctor.obj x) (𝟙 _))
  obtain ⟨f,hf',he⟩ := bigJFixed_model_eval_explicit (Y := Y) (W := F) hQ Z hZ
    i x₂ E₂ v₂ P μ _ e₂ ((bigJFixed_model_marks_iff ..).mp hw) q γ c hU sq
  obtain ⟨η,hη⟩ := he j (pulledCurveSection q.left s e) (pulledCurveSection_over q.left s e) hs t ζ
  let ι := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q.left ≪≫
    (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory q.left).symm
  have eq := bigJFixed_loop_value (Q := Q) ι s e Y.structureMap pt hQ.1 (SDM Y.scheme)
    Z hU hW act α _ _ (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm
    χ i' u v' hi hχ t η b hb
  erw [hη,hf',← Category.assoc a₂,hm,Category.assoc,Category.assoc _ _ b,eq]
  rfl

end HodgeAtoms.Stack
