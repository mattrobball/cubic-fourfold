module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_labels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_line
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_output
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_marked_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_forget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.realized_marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose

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
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

local notation "S" => Spec (CommRingCat.of ℂ)
open Stack AlgebraicTopology.Singular
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ j p


attribute [local irreducible] instCategoryDerivedCategory


open scoped MonoidalCategory ZeroObject
attribute [local irreducible] stackFiniteLocallyFree_toEtale

local notation "Tr" => (splitTorusOver base (ULift.{0} (Fin 1))).X
local notation "Wq(" Q ")" => StackOver.X (groupSchemeActionProduct Tr Q)


open DerivedCategory TauCeti.SheafOfModules HodgeAtoms.BigJAssembly
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M
open scoped ZeroObject

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y : SmoothProjectiveComplexVariety} {K : D[schemeStack Y.scheme]}
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St Wq(Q) ⟶ St (schemeStack L₀.left)) (w₀ : St Q.X ⟶ St Wq(Q))
    (hw : w₀.vcomp (actFst (G := Tr) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
    (hw' : w₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) =
      Pseudofunctor.StrongTrans.id (St Q.X))
    {s₀ : St Q.X ⟶ St Wq(Q)} (us : s₀ ≫ groupSchemeActionProjectionPseudofunctor Tr Q ≅ 𝟙 (St Q.X))
    (T₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (φY : K ≅ T₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hK : IsBundleComplex K) (O : RelativeDmCotangentPresentation Q.toBase)
    (z₀ : Over.mk (𝟙 base) ⟶ Tr)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J) (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj (complexDual K))
    {F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
    [AlgebraicGeometry.IsClosedImmersion f.left] {n m h₀ : ℕ} (u : Fin (n+1) ↪ Fin m) (σ : Fin h₀ → Fin m)
    (d : H₂(F)) (β : Fin (n+1) → H₂(Y)) (total : H₂(Y)) (X : FppfSliceStack S)
    (p : X.val ⟶ Degree(F, m+1, d))
    (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
    (gl : X.val ⟶ Degree(Y, h₀+1, total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (lift : ∀ (U : Over S) j,
      MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (glued : bigJFixed_isOrderedGluing f u σ d β total X p q gl tag lift)
    (degree : (show H₂(Y) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total)
    (ι : StackOver.Hom Q (OnBase X))
    (free : ∀ i, i ∉ Set.range u → (Finset.univ.filter fun a => σ a = i).card = 1)
    (fix : ∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (z : V ⟶ F.scheme),
      y.snd.down.as = z ≫ f.left →
        (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as)

/-- A family of maps to the members of a permuted family comes from a family of maps to the members
in their own order. -/
theorem bigJFixed_unpermute {C : Type*} [Category* C] {n : ℕ} {A : C} {B : Fin n → C}
    (σ : Fin n ≃ Fin n) (r : ∀ j, A ⟶ B (σ j)) : ∃ q : ∀ j, A ⟶ B j, ∀ j, r j = q (σ j) := by
  refine ⟨fun j => r (σ.symm j) ≫ eqToHom (congrArg B (σ.apply_symm_apply j)),fun j => ?_⟩
  have key : ∀ a, (ha : a = j) → r j = r a ≫ eqToHom (congrArg (fun a => B (σ a)) ha) := by
    rintro _ rfl
    exact (Category.comp_id _).symm
  exact key _ (σ.symm_apply_apply j)

/-- A map that commutes with two operators commutes with their differences from the identity, after
an isomorphism of the target. -/
theorem bigJFixed_class_square {C : Type*} [Category* C] [Preadditive C] {B Z Z' : C} (ζ : Z ≅ Z')
    {d : B ⟶ B} {b : B ⟶ Z} {e : Z ⟶ Z} (h : d ≫ b = b ≫ e) :
    (d - 𝟙 B) ≫ b ≫ ζ.hom = (b ≫ ζ.hom) ≫ ζ.inv ≫ (e - 𝟙 Z) ≫ ζ.hom := by
  rw [Category.assoc,Iso.hom_inv_id_assoc,Preadditive.sub_comp,Preadditive.sub_comp,
    Preadditive.comp_sub,← Category.assoc d,h,Category.assoc,Category.id_comp,Category.id_comp]

/-- At an actual marking the section operator of a cartesian orbit and the node operator commute
with the evaluation. -/
theorem bigJFixed_cartesian_marked_value {k : ℕ} {β : H₂(Y)} (hZ : IsBundleComplex (complexDual K))
    (g : StackOver.Hom Q M(Y,k,β)) (P : PrestableTheory Y k β) (μ : P.CurveModel)
    (v : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p)) (A : D[Q.X]) (a : A ⟶ A)
    (w : ∀ l (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,β,𝟙 Y.over,l),s) →
      (A ⟶ tg(Y,hQ,complexDual K,s))) (ew : _)
    (orb : bigJFixed_cartesian_orbit hQ (complexDual K) pt hW act α g P μ v A a w ew)
    (j : Fin k) (t : I(Q,Y)) (ζ : Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,β,𝟙 Y.over,j),t))
    (b : tg(Y,hQ,complexDual K,t) ⟶ tg(Y,hQ,complexDual K,t))
    (hb : bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α t b) :
    a ≫ w j t ζ = w j t ζ ≫ b :=
  bigJFixed_marked_value hQ (complexDual K) pt hW act α g P μ v A a w hZ (Over.w P.map).symm
    ((bigJFixed_realized_marked ..).mpr ⟨ew,bigJFixed_cartesian_forget hQ _ pt hW act α g P μ v A a w ew orb⟩)
    j t ζ b hb

include hw hw' hK hz glued degree free fix in
seal unboundedTotalDirectImage dmStackDerivedPullback in
set_option cleanup.letToHave false in
/-- **The series of the arms at the trivial character.** On an ordered gluing take a total piece,
the pieces of the arms with their domain operators, and for every arm the unipotent summand of its
domain with a complement. Then the pieces of the centre and of the arms, in the order of attaching,
form a based series over the total, the domain of the centre is its own unipotent summand, and the
sum of the complements of the arms is a complement of the sum of the unipotent summands. The
sections have the ordered normalization at the trivial character in the arms' own order, with the
nodes read in any isomorphic coordinates, and the evaluations at the nodes commute with the
operators. -/
theorem bigJFixed_class_series :
    let Z := complexDual K
    ∀ (_ : ∀ {k : ℕ} {δ₁ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ₁)),
      ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory T₀ φY Θ) ∧
      ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops
        (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V ∧
      ∀ ω, V ω →
      ∃ d w, bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ ω _ d w (Iso.refl _)),
    let k := fun j => (Finset.univ.filter fun a => σ a = u j).card
    let xF : StackOver.Hom Q M(F,m+1,d) := atQ(ι,real(X,F,m+1,d,p))
    let xA : ∀ j, StackOver.Hom Q M(Y,k j+1,β j) := fun j => atQ(ι,real(X,Y,k j+1,β j,q j))
    let g : StackOver.Hom Q M(Y,h₀+1,total) := atQ(ι,real(X,Y,h₀+1,total,gl))
    ∀ (B₀ : D[Q.X]) (BA : Fin (n+1) → D[Q.X]) (d₀ : B₀ ⟶ B₀) (dA : ∀ j, BA j ⟶ BA j)
      (b₀ : ∀ l (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,f,l),s) →
        (B₀ ⟶ tg(Y,hQ,Z,s)))
      (bA : ∀ j l (s : I(Q,Y)),
        Cell(Q.X,schemeStack Y.scheme;(xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,l),s) →
        (BA j ⟶ tg(Y,hQ,Z,s)))
      (E₀ : Fin (m+1) → StackFiniteLocallyFreeModule Q.X)
      (EA : ∀ j, Fin (k j+1) → StackFiniteLocallyFreeModule Q.X)
      (rA : ∀ j, Fin (k j+1) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
      (Ar : ∀ j, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (BA j))
      (κ : Fin (n+1) → Fin 1 →₀ ℤ),
    bigJFixed_centre_orbit hQ Z pt hW act α f xF B₀ d₀ b₀ →
    (∃ L : Fin (m+1) → StackFiniteLocallyFreeModule M(F,m+1,d).X,
      (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule F (m+1) d
        (stableMapDMRealization_dm F (m+1) d).1
        (chosenStableMapMarkedCotangentPresentation F (m+1) d (stableMapDMRealization_dm F (m+1) d).1) j)) ∧
      (∀ j, E₀ j = stackFiniteLocallyFree_pullback xF.left (L j))) →
    (∀ j : Fin (n+1), ∃ (P : PrestableTheory Y (k j+1) (β j)) (μ : P.CurveModel)
      (V : Cell(Q.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p) → Prop)
      (ω : Cell(Q.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p)),
      bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ (xA j) P V ∧ V ω ∧
      (∀ l, BigJFixedSurvivor ((xA j).left.vcomp P.p) ω μ.b l (EA j l) (rA j l)) ∧
      ∃ ew, bigJFixed_cartesian_orbit hQ Z pt hW act α (xA j) P μ ω (BA j) (dA j) (bA j) ew ∧
        bigJFixed_based_model hQ T₀ φY P (xA j) ew ω (Ar j).t (Ar j).l (Ar j).ψ O (Ar j).p (Ar j).m) →
    (∀ j, rA j (Fin.last (k j)) = fun R a =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap z₀.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj a).down.as.op) (splitTorusMonomial base (κ j))) →
    let Tg := fun s : I(Q,Y) => tg(Y,hQ,Z,s)
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) ι) X
    let Lc := fun (j : Fin (n+1)) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[Q.X] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (E₀ (u (Fin.revPerm j)).castSucc) ⊗
        EtaleOf (EA (Fin.revPerm j) (Fin.last (k (Fin.revPerm j)))) else 0))⟦(1 : ℤ)⟧
    ∀ (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel) {V₀}
      (_ : bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V₀)
      (v : _) (_ : V₀ v)
    (A : D[Q.X]) (x : A ⟶ A)
    (w : ∀ i (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,h₀+1,total,𝟙 Y.over,i),s) →
      (A ⟶ Tg s))
    (Ft : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) A) (ew : _)
    (_ : bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ v A x w ew)
    (_ : bigJFixed_based_model hQ T₀ φY P g ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m)
    (l : (dmStackDerivedPullback (schemeStackMap f.left) (SDM Y.scheme) (SDM F.scheme)).obj Z ⟶
      (dmStackDerivedPullback (schemeStackMap f.left) (SDM Y.scheme) (SDM F.scheme)).obj Z)
    (_ : bigJFixed_node_action (SDM F.scheme) (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase)
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) Z α (schemeStackMap f.left) l)
    (t : Fin (n+1) → I(Q,Y))
    (L : ∀ j, Cell(Q.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,f,(u j).castSucc),t j))
    (R : ∀ j, Cell(Q.X,schemeStack Y.scheme;
      (xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,Fin.last (k j)),t j))
    (e : ∀ j, Tg (t j) ⟶ Tg (t j))
    (_ : ∀ j, bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α (t j) (e j))
    {Zs : Fin (n+1) → D[Q.X]} (ζ : ∀ j, Tg (t j) ≅ Zs j)
    (_ : ∀ j, Triangle.mk (Ar j).p (Ar j).t (Ar j).m ∈ distTriang D[Q.X])
    (vi : ∀ j, (Ar j).P ⟶ (Ar j).P) (_ : ∀ j, (Ar j).t ≫ vi j = (Ar j).l ≫ (Ar j).t)
    (_ : ∀ j, vi j ≫ (Ar j).m = (Ar j).m)
    (_ : ∀ j, PerfectAmplitudeComplex Q.X hQ.1 (Ar j).P)
    {Ya Ca : Fin (n+1) → D[Q.X]} (Ta : ∀ j, Retract (Ya j) (Ar j).P)
    (_ : ∀ j, bigJFixed_spectral_retract ((fun v : (Ar j).P ⟶ (Ar j).P => v ≫ v)^[2]
      (vi j - 𝟙 (Ar j).P)) (Ta j))
    (ka : ∀ j, Ya j ⊞ Ca j ≅ (Ar j).P) (_ : ∀ j, biprod.inl ≫ (ka j).hom = (Ta j).i),
    ∃ (r₀ : A ⟶ B₀) (rA : ∀ j, A ⟶ BA j)
      (C : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B₀),
      let Bi : Fin ((n+1)+1) → D[Q.X] := Fin.cons (α := fun _ => D[Q.X]) B₀ fun j => BA (Fin.revPerm j)
      let res : ∀ i, A ⟶ Bi i := Fin.cons (α := fun i => A ⟶ Bi i) r₀ fun j => rA (Fin.revPerm j)
      let Dp : ∀ i, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (Bi i) :=
        Fin.cons (α := fun i => BigJFixedBasedPiece _ (Bi i)) C fun j => Ar (Fin.revPerm j)
      let Yi : Fin ((n+1)+1) → D[Q.X] := Fin.cons (α := fun _ => D[Q.X]) C.P fun j => Ya (Fin.revPerm j)
      let va : ∀ i, (Dp i).P ⟶ (Dp i).P :=
        Fin.cons (α := fun i => (Dp i).P ⟶ (Dp i).P) (𝟙 C.P) fun j => vi (Fin.revPerm j)
      let Ti : ∀ i, Retract (Yi i) (Dp i).P :=
        Fin.cons (α := fun i => Retract (Yi i) (Dp i).P) (Retract.refl C.P) fun j => Ta (Fin.revPerm j)
      let Aw : Fin ((n+1)+1) → D[Q.X] := Fin.cons (α := fun _ => D[Q.X]) B₀ BA
      let opA : ∀ i, Aw i ⟶ Aw i :=
        Fin.cons (α := fun i => Aw i ⟶ Aw i) (d₀ - 𝟙 B₀) fun j => dA j - 𝟙 (BA j)
      let opZ : ∀ j, Zs j ⟶ Zs j := fun j => (ζ j).inv ≫ (e j - 𝟙 (Tg (t j))) ≫ (ζ j).hom
      let bw : ∀ j, Aw 0 ⟶ Zs j := fun j => b₀ (u j).castSucc (t j) (L j) ≫ (ζ j).hom
      let cw : ∀ j, Aw j.succ ⟶ Zs j := fun j => bA j (Fin.last (k j)) (t j) (R j) ≫ (ζ j).hom
      bigJFixed_series_origin hQ T₀ φY f xF b₀ O C ∧
      bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack Q) Bi (Dp 0) (fun j => Dp j.succ)
        Ft sI Lc res ∧
      (∀ i, Triangle.mk (Dp i).p (Dp i).t (Dp i).m ∈ distTriang D[Q.X]) ∧
      (∀ i, (Dp i).t ≫ va i = (Dp i).l ≫ (Dp i).t) ∧
      (∀ i, va i ≫ (Dp i).m = (Dp i).m) ∧
      (∀ i, Epi ((homologyFunctor Mod[Q.X] 0).map (Dp i).t)) ∧
      (∀ i, PerfectAmplitudeComplex Q.X hQ.1 (Dp i).P) ∧
      PerfectAmplitudeComplex Q.X hQ.1 (⨁ fun i => (Dp i).P) ∧
      (∀ i, bigJFixed_spectral_retract ((fun v : (Dp i).P ⟶ (Dp i).P => v ≫ v)^[2]
        (va i - sI 0 (Dp i).P)) (Ti i)) ∧
      (Ti 0).r ≫ (Ti 0).i = 𝟙 (Dp 0).P ∧
      (∀ {M : D[Q.X]} (_ : M ≅ ⨁ Ca), ∃ j : (⨁ Yi) ⊞ M ≅ ⨁ fun i => (Dp i).P,
        biprod.inl ≫ j.hom = biproduct.map fun i => (Ti i).i) ∧
      ((∀ j, κ j ≠ 0) → ∀ A ∈ (List.ofFn fun j => Lc j 0).reverse,
        IsZero A ∧ ∃ M : Mod[Q.X], Vec[Q.X] M ∧ Nonempty ((singleFunctor Mod[Q.X] (-1)).obj M ≅ A)) ∧
      bigJFixed_weight_normalization Aw Zs (x - 𝟙 A) opA opZ
        (Fin.cons (α := fun i => A ⟶ Aw i) r₀ rA) bw cw ∧
      (∀ j, opA 0 ≫ bw j = bw j ≫ opZ j) ∧ ∀ j, opA j.succ ≫ cw j = cw j ≫ opZ j := by
  intro Z test k xF xA g B₀ BA d₀ dA b₀ bA E₀ EA rA' Ar κ ho hl ha hr Tg sI Lc P μ V₀ hV v hv A x w Ft ew
    orb mod l hnl t L R e act' Zs ζ tri vi hvi hvm hP Ya Ca Ta hTa ka hka
  have hZ : IsBundleComplex (complexDual K) := complexDual_isBundleComplex hK
  obtain ⟨part,lab,-,-,-,out⟩ := bigJFixed_series_apply hQ t₀ w₀ hw hw' us T₀ φY hK O z₀ hz pt hW act
    α f u σ d β total X p q gl tag lift glued degree ι free fix test B₀ BA d₀ dA b₀ bA E₀ EA rA' Ar κ ho hl
    ha hr
  have cls := bigJFixed_class_output hQ T₀ φY pt hW act α _ _ _ _ _ _ _ _ _ _ _ O _ g P μ v z₀ Lc
    (out P μ hV v hv).2 A x w Ft ew orb mod (fun j => t (Fin.revPerm j)) (fun j => L (Fin.revPerm j))
    (fun j => R (Fin.revPerm j)) (fun j => e (Fin.revPerm j)) (fun j => act' (Fin.revPerm j))
    (fun j => tri (Fin.revPerm j)) (fun j => vi (Fin.revPerm j)) (fun j => hvi (Fin.revPerm j))
    (fun j => hvm (Fin.revPerm j)) (fun j => hP (Fin.revPerm j)) (fun j => Ta (Fin.revPerm j))
    (fun j => hTa (Fin.revPerm j)) (Ca := fun j => Ca (Fin.revPerm j)) (fun j => ka (Fin.revPerm j))
    (fun j => hka (Fin.revPerm j))
  obtain ⟨r,C,c₁,c₂,c₃,-,c₅,c₆,c₇,c₈,c₉,c₁₀,c₁₁,c₁₂,c₁₃⟩ := cls
  obtain ⟨rA,hrA⟩ := bigJFixed_unpermute (B := BA) Fin.revPerm fun j => r j.succ
  have er : r = Fin.cons (α := fun i => A ⟶ (Fin.cons (α := fun _ : Fin ((n+1)+1) => D[Q.X]) B₀
      (fun j => BA (Fin.revPerm j)) i : D[Q.X])) (r 0) fun j => rA (Fin.revPerm j) :=
    funext (Fin.cases rfl hrA)
  refine ⟨r 0,rA,C,c₁,?_,c₅,c₆,c₇,c₈,c₉,c₁₀,c₁₁,c₁₂,?_,?_,?_,?_,?_⟩
  · rw [← er]
    exact c₂
  · intro M eM
    exact c₁₃ (eM ≪≫ (biproduct.reindex Fin.revPerm Ca).symm)
  · intro hκ
    exact bigJFixed_class_lines Q.X (fun j => κ (Fin.revPerm j)) (fun j => hκ _) _
  · refine bigJFixed_weight_reindex Fin.revPerm ζ (x - 𝟙 A) (d₀ - 𝟙 B₀) (fun j => dA j - 𝟙 (BA j))
      (fun j => e j - 𝟙 (Tg (t j))) (r 0) rA (fun j => b₀ (u j).castSucc (t j) (L j))
      (fun j => bA j (Fin.last (k j)) (t j) (R j)) ?_
    rw [← er]
    have ed : (Fin.cons (α := fun i => (Fin.cons (α := fun _ : Fin ((n+1)+1) => D[Q.X]) B₀
        (fun j => BA (Fin.revPerm j)) i : D[Q.X]) ⟶ Fin.cons (α := fun _ : Fin ((n+1)+1) => D[Q.X]) B₀
        (fun j => BA (Fin.revPerm j)) i) (d₀ - 𝟙 B₀) fun j => dA (Fin.revPerm j) - 𝟙 (BA (Fin.revPerm j))) =
        fun i => (Fin.cons (α := fun i => (Fin.cons (α := fun _ : Fin ((n+1)+1) => D[Q.X]) B₀
        (fun j => BA (Fin.revPerm j)) i : D[Q.X]) ⟶ Fin.cons (α := fun _ : Fin ((n+1)+1) => D[Q.X]) B₀
        (fun j => BA (Fin.revPerm j)) i) d₀ (fun j => dA (Fin.revPerm j)) i) - 𝟙 _ :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [ed]
    exact c₃
  · intro j
    exact bigJFixed_class_square (ζ j) (bigJFixed_centre_marked_value hQ Z pt hW act α xF f B₀ d₀ b₀ hZ ho
      l hnl (u j).castSucc (t j) (L j) (e j) (act' j))
  · intro j
    obtain ⟨P',μ',V',ω',-,-,-,ew',orb',-⟩ := ha j
    exact bigJFixed_class_square (ζ j) (bigJFixed_cartesian_marked_value hQ pt hW act α hZ (xA j) P' μ' ω'
      (BA j) (dA j) (bA j) ew' orb' _ (t j) (R j) (e j) (act' j))

end HodgeAtoms.Stack
