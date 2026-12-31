module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_tail
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_cycles_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tail_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_centre_join
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_recovery
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_explicit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tail_duals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tail_arms_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sections_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_data
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_arm_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_rank_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_join
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_arms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.join_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_lines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_complement
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.Stack DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "pt₀" => (⟨schemeStack SC, 𝟙 (schemeStack SC).toSchPseudofunctor⟩ : StackOver SC)
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z
local notation "dtri(" hY "," hM "," hN "," t "," g "," c ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN c

local notation "Tor₁" => (splitTorusOver SC (ULift.{0} (Fin 1))).X
local notation "Hom" => StackOver.Hom
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack SC)) inferInstance _ _ _
local notation "valAt(" f "," V "," z ")" => (((Over.Hom.left f).app V).toFunctor.obj z).down.as
local notation "Bz(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)


open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] degreeStableMapProperty_isClosed
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "proj[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Degree(" Y "," h "," d ")" => (degreeStableMapProperty Y h d).fullsubcategory
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p
local notation "atQ(" j "," p ")" => @CategoryStruct.comp (Over (schemeStack SC)) inferInstance _ _ _ j p
local notation "cnt(" σ "," u "," j ")" => (Finset.univ.filter fun a => σ a = u j).card
local notation "Kc(" PY "," Y ")" => (PY).cotangentObject (dm (SmoothProjectiveComplexVariety.scheme Y)) bas
local notation "Ab(" P ")" => (⟨(P).B,(P).theory.b⟩ : StackOver SC)
local notation "ptY(" z "," cover ")" => ((z ≫ (Iso₀).hom.hom.hom) ≫ (cover).hom.hom)
local notation "tgt(" cover ")" => ((Iso₀).hom.hom.hom.left ≫ (cover).hom.hom.left)
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ
local notation "Wq(" Q ")" => StackOver.X (groupSchemeActionProduct Tor₁ Q)


attribute [local irreducible] dmStackDerivedPullback inducedEtaleRingedToposMorphism
  RelativeDmCotangentPresentation.cotangentObject

local notation "dn[" b "]" => Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) b
local notation "PB" => stackFiniteLocallyFree_pullback
variable {q : ℕ} {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    [AlgebraicGeometry.IsClosedImmersion i.left] (z₀ : Over.mk (𝟙 SC) ⟶ Tor₁)
    -- the node
    (PY : RelativeDmCotangentPresentation (sm Y.structureMap))
    (PF : RelativeDmCotangentPresentation (sm F.structureMap))
    (hCY : IsBundleComplex (PY.cotangentObject (dm Y.scheme) bas))
    (hCF : IsBundleComplex (PF.cotangentObject (dm F.scheme) bas))
    (ci : (sm i.left ≫ sm Y.structureMap : rep F.over.left ⟶ rep SC) ≅ sm F.structureMap ≫ 𝟙 (rep SC))
    (Pc : Retract (PF.cotangentObject (dm F.scheme) bas)
      ((dmStackDerivedPullback (sm i.left) (dm Y.scheme) (dm F.scheme)).obj
        (PY.cotangentObject (dm Y.scheme) bas)))
    (hPc : Pc.r = (RelativeDmCotangentDescent (dm Y.scheme) (dm F.scheme) bas bas
      (sm Y.structureMap) (sm F.structureMap) (sm i.left) (𝟙 _) ci PY PF).val)
    (eT : (dmStackDerivedPullback (sm i.left) (dm Y.scheme) (dm F.scheme)).obj
        (complexDual (PY.cotangentObject (dm Y.scheme) bas)) ≅
      complexDual ((dmStackDerivedPullback (sm i.left) (dm Y.scheme) (dm F.scheme)).obj
        (PY.cotangentObject (dm Y.scheme) bas)))
    (heT : eT.hom = dualPullback (dm Y.scheme) (dm F.scheme) (sm i.left)
      (PY.cotangentObject (dm Y.scheme) bas))
    (Rt : Retract (complexDual (PF.cotangentObject (dm F.scheme) bas))
      ((dmStackDerivedPullback (sm i.left) (dm Y.scheme) (dm F.scheme)).obj
        (complexDual (PY.cotangentObject (dm Y.scheme) bas))))
    (hRti : Rt.i = complexDualMap Pc.r ≫ eT.inv)
    (hRtr : Rt.r = eT.hom ≫ complexDualMap Pc.i)


variable (cover : T₁ ⟶ T₁)
    (hz₀ : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial SC v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (aY : DmStackGroupAction (G := (T₁).X) (schemeStack Y.scheme) (sm Y.structureMap))
    (hW : IsDeligneMumford GP((T₁).X,Y))
    (act : StackInGroupoids.Hom GP((T₁).X,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (dm Y.scheme) hW).obj (complexDual Kc(PY,Y)) ⟶
      (dmStackDerivedPullback proj[(T₁).X,Y] (dm Y.scheme) hW).obj (complexDual Kc(PY,Y)))

variable (ℓ : (pull(sm i.left,dm Y.scheme,dm F.scheme)).obj (complexDual Kc(PY,Y)) ⟶
      (pull(sm i.left,dm Y.scheme,dm F.scheme)).obj (complexDual Kc(PY,Y)))
    (hℓ : bigJFixed_node_action (dm F.scheme) (dm Y.scheme) hW proj[(T₁).X,Y] act
      (actFst (G := (T₁).X) YS(Y).toBase)
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap (ptY(z₀,cover)).left)) (complexDual Kc(PY,Y)) α (sm i.left) ℓ)
    (htR : bigJFixed_spectral_retract (ℓ - 𝟙 _) Rt)

variable {m h : ℕ} (u : Fin (q+1) ↪ Fin m) (σ : Fin h → Fin m)
    (d : H₂(F)) (β : Fin (q+1) → H₂(Y)) (total : H₂(Y)) (W : FppfSliceStack SC)
    (pc : W.val ⟶ Degree(F,m+1,d))
    (pa : ∀ j, W.val ⟶ Degree(Y,cnt(σ,u,j)+1,β j))
    (gl : W.val ⟶ Degree(Y,h+1,total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 SC) (cnt(σ,u,j)+1) → Prop)
    (lift : ∀ (U : Over SC) j, MarkedMapObject Y.over.hom U.hom (cnt(σ,u,j)+1) → Prop)
    (glued : bigJFixed_isOrderedGluing i u σ d β total W pc pa gl tag lift)
    (degree : (show H₂(Y) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) d) + ∑ j, β j = total)
    (free : ∀ j, j ∉ Set.range u → (Finset.univ.filter fun a => σ a = j).card = 1)
    (fixed : ∀ (V : Scheme.{0}) (p : (St GP((T₁).X,Y)).obj ⟨op V⟩) (z : V ⟶ F.scheme),
      p.snd.down.as = z ≫ i.left → (((aY.smul.app ⟨op V⟩).toFunctor).obj p).down.as = p.snd.down.as)
    -- The arms

variable {Ba : Fin (q+1) → FppfSliceStack SC} (hJ : ∀ j, IsSeparatedDMFiniteType (OnBase (Ba j)))
    (connected : ∀ j, ConnectedSpace (StackPoints (OnBase (Ba j)).X))
    (curve : ∀ j, PrestableTheory Y (cnt(σ,u,j)+1) (β j)) (models : ∀ j, (curve j).CurveModel)
    (maps : ∀ j, Hom (OnBase (Ba j)) Ab(curve j))
    (O : ∀ j, RelativePerfectObstructionTheory (maps j).left (hJ j).1 (curve j).theory.hB)
    (ends : ∀ j, Hom (OnBase (Ba j)) (schemeOverStack F.over))
    (incl : ∀ j, Hom (OnBase (Ba j)) M(Y,cnt(σ,u,j)+1,β j))
    (z₁ : Fin (q+1) → (Over.mk (𝟙 SC) ⟶ Tor₁))
    (weight : ∀ j, Fin (cnt(σ,u,j)+1) → ULift.{0} (Fin 1) →₀ ℤ)
    (line : ∀ j, Fin (cnt(σ,u,j)+1) → StackFiniteLocallyFreeModule (OnBase (Ba j)).X)
    (rankL : ∀ j l x t, ((line j l).pullback x).rank t = 1)
    (nz : ∀ j, weight j (Fin.last _) ≠ 0)

variable (blocks : ∀ j, BigJFixedArmBlock (F₁ := F.over) (curve j) (models j) PY (Iso.refl Kc(PY,Y)) z₀ (z₁ j)
      cover aY hW act α (hJ j) (incl j) (weight j) (line j) (maps j) (O j) PF (sm i.left) Rt.r)
    (evs : ∀ j, Nonempty Cell((OnBase (Ba j)).X,schemeStack Y.scheme;
      (incl j).left.vcomp ev(Y,cnt(σ,u,j)+1,β j,𝟙 Y.over,Fin.last _),(ends j).left.vcomp (sm i.left)))

variable {s₁ s₀ : Fin (q+1) → ℕ}
    {X : StackOver SC} {hX : IsSeparatedDMFiniteType X}
    {pr₀ : Hom X (OnBase (Ba (Fin.last q)))} {prA : ∀ j : Fin q, Hom X (OnBase (Ba j.castSucc))}
    {cyc : Σ d : ℤ, rationalChowGroup X.X d}
    (th₀ : BigJProductTheory (hJ (Fin.last q)) (fun j : Fin q => hJ j.castSucc)
      (i₀ := maps (Fin.last q)) ((curve (Fin.last q)).theory.hB_dim) (O (Fin.last q))
      (i := fun j => maps j.castSucc) (fun j => (curve j.castSucc).theory.hB_dim) (fun j => O j.castSucc)
      (s₁ (Fin.last q)) (s₀ (Fin.last q)) (fun j => s₁ j.castSucc) (fun j => s₀ j.castSucc)
      hX pr₀ prA cyc)
    (hth : BigJProductArms th₀)
    -- the centre

variable (T₂ : PrestableTheory F (m+1) d)
    (hM : IsSeparatedDMFiniteType M(F,(m+1),d))
    {ic : St M(F,(m+1),d).X ⟶ St T₂.base.X} (hic : HEq ic T₂.p)
    (hico : ic ≫ T₂.base.toBase = M(F,(m+1),d).toBase)
    {Ec : RelativePerfectObstructionTheory ic hM.1 T₂.theory.hB} (hEc : HEq Ec T₂.theory.pot)
    -- the product with the centre
    {P Dp : StackOver SC} (hP : IsSeparatedDMFiniteType P) (x : Hom P X) (y : Hom P M(F,(m+1),d))
    {dp : ℤ} (hDp : SmoothAlgebraicStackOfDimension Dp dp) (kp : Hom P Dp)
    (Gp : RelativePerfectObstructionTheory kp.left hP.1 hDp.1)
    (La : TheorySummand th₀.G Gp x.left) (Rc : TheorySummand Ec Gp y.left) (hsum : La.IsSum Rc)
    (hproduct : La.IsProduct (B := T₂.base) Rc) (dim : dp = th₀.t + (((m+1 : ℕ) : ℤ) - 3))
    -- the evaluations

variable (c : Hom M(F,(m+1),d) (schemeOverStack (schemePower F.over (q+1))))
    (b : Hom X (schemeOverStack (schemePower F.over (q+1))))
    (t : Hom P (schemeOverStack Bz(schemePower F.over (q+1))))
    (centre : ∀ _ : Fin (q+1), Hom M(F,(m+1),d) (schemeOverStack F.over))
    (hcentre : ∀ k, (centre k).left = value(F,(m+1),d,(u k).castSucc))
    (hc : ∀ (k : Fin (q+1)) V z, valAt(c,V,z) ≫ pr(F.over,q+1,k) = valAt((centre k),V,z))
    (hb₀ : ∀ V z, valAt(b,V,z) ≫ pr(F.over,q+1,Fin.last q) =
      valAt((ends (Fin.last q)),V,((Over.Hom.left pr₀).app V).toFunctor.obj z))
    (hb : ∀ (j : Fin q) V z, valAt(b,V,z) ≫ pr(F.over,q+1,j.castSucc) =
      valAt((ends j.castSucc),V,((Over.Hom.left (prA j)).app V).toFunctor.obj z))
    (ht₁ : ∀ V z, valAt(t,V,z) ≫
      pullback.fst (schemePower F.over (q+1)).hom (schemePower F.over (q+1)).hom =
        valAt(b,V,((Over.Hom.left x).app V).toFunctor.obj z))
    (ht₂ : ∀ V z, valAt(t,V,z) ≫
      pullback.snd (schemePower F.over (q+1)).hom (schemePower F.over (q+1)).hom =
        valAt(c,V,((Over.Hom.left y).app V).toFunctor.obj z))
    (diag : Hom (schemeOverStack (schemePower F.over (q+1)))
      (schemeOverStack Bz(schemePower F.over (q+1))))
    (hdiag : diag.left = sm (pullback.diagonal (schemePower F.over (q+1)).hom))
    -- the ordered part and the split cover of the component

variable {U Z₀ : StackOver SC} (hU : IsSeparatedDMFiniteType U)
    (properU : dmFiniteTypeProperStacks.IsProperStack U) (gp : Nonempty (GeometricPoint U.X))
    (w : Hom U (StackOver.twoFibreProduct t diag))
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0) {m₁ m₀ : ℕ}
    (hZ₀ : IsSeparatedDMFiniteType Z₀) (p₀ : Hom Z₀ pt₀) (f₀ : Hom U Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack SC) p₀.left hZ₀.1 hpt.1)
    (J : Type) [Fintype J] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Z₀.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (R : SpaceRep f₀.left v)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : J => 𝟙 V)) ≅ Over.mk R.toBase))

variable (inc : Hom U (OnBase W)) (wa : ∀ j, Hom U (OnBase (Ba j)))
    (cC : Nonempty Cell(U.X,M(F,m+1,d).X;
      (w.left.vcomp (StackOver.twoFibreProductFst t diag).left).vcomp y.left,
      (atQ(inc,real(W,F,m+1,d,pc)) : Hom U M(F,m+1,d)).left))
    (cA : ∀ j, Nonempty Cell(U.X,(OnBase (Ba j)).X;
      (w.left.vcomp (StackOver.twoFibreProductFst t diag).left).vcomp
        (x.left.vcomp (Fin.lastCases (motive := fun j => Hom X (OnBase (Ba j))) pr₀ prA j).left),
      (wa j).left))
    (cI : ∀ j, Nonempty Cell(U.X,M(Y,cnt(σ,u,j)+1,β j).X;(wa j).left.vcomp (incl j).left,
      (atQ(inc,real(W,Y,cnt(σ,u,j)+1,β j,pa j)) : Hom U M(Y,cnt(σ,u,j)+1,β j)).left))
    {R₀ : StackOver SC} (ιf : Hom Z₀ R₀) (ψ : Hom (OnBase W) R₀)
    (comm : Nonempty Cell(U.X,R₀.X;f₀.left.vcomp ιf.left,inc.left.vcomp ψ.left))

variable (whole :
    ∃ (P : PrestableTheory Y (h+1) total) (curve : P.CurveModel) (rk₀ : ℤ),
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)

    (inc : StackOver.Hom Q (OnBase W)) (f₀ : StackOver.Hom Q Z₀)
    (_ : Nonempty Cell(Q.X,R₀.X; f₀.left.vcomp ιf.left, inc.left.vcomp ψ.left))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct Tor₁ Q).X),
    u₀.vcomp (actFst (G := Tor₁) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tor₁)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct Tor₁ Q).X),
    sQ.vcomp (actFst (G := Tor₁) Q.toBase) = Q.toBase.vcomp (schemeStackMap z₀.left) →
    ∀ (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q) = Pseudofunctor.StrongTrans.id (St Q.X))
    (O : RelativeDmCotangentPresentation Q.toBase),
    let x : StackOver.Hom Q M(Y,(h+1),total) := atQ(inc,real(W,Y,(h+1),total,gl))
    let tgt := (actFst (G := Tor₁) Q.toBase).vcomp (schemeStackMap (tgt(cover)))
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let sI := fun (i : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) X
    ∃ V₀, @bigJFixed_section_loops Y (h+1) total Q _ (groupSchemeActionProjectionPseudofunctor Tor₁ Q) u₀ sQ us (T₁).X inferInstance aY tgt x P V₀ ∧
    ∃ v, V₀ v ∧
    ∃ (B : D[Q.X]) (s : B ⟶ B)
      (evs : ∀ (j : Fin (h+1)) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,(h+1),total,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (B ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual Kc(PY,Y))))
      (Ft : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)
      (y : Ft.P ⟶ Ft.P) (Y₀ X₀ : D[Q.X]) (Pf : Retract Y₀ B) (Pt : Retract X₀ Ft.P),
    (∃ ew, bigJFixed_cartesian_orbit hQ (complexDual Kc(PY,Y)) ptY(z₀,cover) hW act α x P curve v B s evs ew ∧
      bigJFixed_based_model hQ PY (Iso.refl Kc(PY,Y)) P x ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m) ∧
    Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang D[Q.X] ∧
    complexDualMap s ≫ Ft.ψ = Ft.ψ ≫ Ft.l ∧
    (Ft.p ≫ Ft.l = Ft.p ∧ Ft.t ≫ y = Ft.l ≫ Ft.t ∧ y ≫ Ft.m = Ft.m) ∧
    Epi ((homologyFunctor (DifferentialStackModules Q.X) 0).map Ft.t) ∧
    PerfectAmplitudeComplex Q.X hQ.1 Ft.P ∧
    (∃ K : (etaleLocallyPerfect Q.X.toSchPseudofunctor).FullSubcategory,
      Nonempty (B ≅ (etaleDerivedModuleEquivalence Q.X hQ.1).functor.obj K.obj.obj)) ∧
    bigJFixed_spectral_retract (s - sI 0 B) Pf ∧
    bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - sI 0 Ft.P)) Pt ∧
    (∀ q : GeometricPoint Q.X, bigJFixed_point_rank hQ.1 q X₀ = rk₀) ∧
    ∀ (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Z₀.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) v)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) v)
      (Sp : SpaceRep f₀.left v)
      (_ : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk Sp.toBase))
      {D₀ : StackOver base} {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D₀ t)
      (q : StackOver.Hom Q D₀) (a : SmoothAtlas D₀.X.toSchPseudofunctor),
      let P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := q.left) hQ.1 hD.1 a
      ∃ (p₁ : StackOver.Hom Q pt₀) (hf : p₁.left = q.left.vcomp D₀.toBase)
        (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := schemeStack base) p₁.left hQ.1 hpt.1)
        (_ : BehrendFantechiConeWitness hQ hpt p₁ E' m₁ m₀)
        (_ : StackCotangentTransitivityForComposite (X := Q.X) (B := D₀.X) (S := schemeStack base)
          q.left D₀.toBase hQ.1 hD.1 hpt.1 P₀ (hf ▸ E'.presentation))
        (e₀ : (f₀.left ≫ p₀.left :
            Q.X.toSchPseudofunctor ⟶ (schemeStack base).toSchPseudofunctor) ≅
          p₁.left ≫ (𝟙 (schemeStack base) : StackInGroupoids.Hom (schemeStack base) (schemeStack base))),
        F₀.IsBaseChangeCompatible E' f₀.left (𝟙 (schemeStack base)) e₀ ∧
        E'.presentation.base = schemeStackSmoothAtlas base ∧
        ∃ (β : (DerivedCategory.Q.obj E'.resolution : D[Q.X]) ⟶ complexDual Y₀)
          (δ : X₀ ⟶ (shiftFunctor D[Q.X] (1 : ℤ)).obj (DerivedCategory.Q.obj E'.resolution))
          (φ' : (DerivedCategory.Q.obj E'.resolution : D[Q.X]) ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack),
          Triangle.mk β (complexDualMap Pf.r ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r) δ ∈ distTriang D[Q.X] ∧
          β ≫ complexDualMap Pf.r ≫ Ft.ψ = φ' ≫ Ft.p ∧
          δ ≫ (shiftFunctor D[Q.X] (1 : ℤ)).map φ' = Pt.i ≫ Ft.m ∧
          IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules Q.X) 0).map φ') ∧
          ∀ n : ℤ, n = -1 → Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules Q.X) n).map φ'))


variable (test : ∀ {Q : StackOver SC} (hQ : IsSeparatedDMFiniteType Q) (_ : Nonempty (GeometricPoint Q.X))
      (u₀ : St Q.X ⟶ St Wq(Q))
      (_ : u₀.vcomp (actFst (G := Tor₁) Q.toBase) = Q.toBase.vcomp (sm (MonObj.one (X := Tor₁)).left))
      (_ : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q) = Pseudofunctor.StrongTrans.id (St Q.X))
      (sQ : St Q.X ⟶ St Wq(Q))
      (_ : sQ.vcomp (actFst (G := Tor₁) Q.toBase) = Q.toBase.vcomp (sm z₀.left))
      (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q) = Pseudofunctor.StrongTrans.id (St Q.X))
      {k : ℕ} {δ₁ : H₂(Y)} (g : Hom Q M(Y,k,δ₁)),
      ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory PY (Iso.refl Kc(PY,Y)) Θ) ∧
      ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops
        (groupSchemeActionProjectionPseudofunctor Tor₁ Q) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq)
        aY ((actFst (G := Tor₁) Q.toBase).vcomp (sm tgt(cover))) g P V ∧
      ∀ ω, V ω →
      ∃ d w, bigJFixed_cartesian_orbit hQ (complexDual Kc(PY,Y)) ptY(z₀,cover) hW act α g P μ ω _ d w (Iso.refl _))

include hCY hCF hPc heT hRti hRtr hz₀ hℓ htR glued degree free fixed connected rankL nz blocks evs
  hth hic hico hEc hsum hproduct dim hcentre hc hb₀ hb ht₁ ht₂ hdiag properU gp hv hs hR cC cA cI comm whole test in
set_option linter.unusedSectionVars false in
set_option cleanup.letToHave false in
/-- Diagonal normalization on the ordered part, from the arm theories and the total family. -/
theorem bigJFixed_positive_end :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over (q+1)).left :=
      (schemePower_projective_integral F (q+1)).1
    BigJAssembly.DiagonalNormalization hP hU hDp kp Gp (Z := schemePower F.over (q+1))
      (TopologicalSpace.dim (schemePower F.over (q+1)).left) bas
      (w.left.vcomp (StackOver.twoFibreProductFst t diag).left)
      (w.left.vcomp (StackOver.twoFibreProductSnd t diag).left)
      (sm (schemePower F.over (q+1)).hom)
      (t.left.vcomp (sm (pullback.fst (schemePower F.over (q+1)).hom (schemePower F.over (q+1)).hom)))
      (t.left.vcomp (sm (pullback.snd (schemePower F.over (q+1)).hom (schemePower F.over (q+1)).hom)))
      hpt m₁ m₀ hZ₀ p₀ f₀ F₀ := by
  classical
  subst hic
  obtain rfl := eq_of_heq hEc
  let g := w.left.vcomp (StackOver.twoFibreProductFst t diag).left
  let uB := cmp w (StackOver.twoFibreProductSnd t diag)
  let xc : Hom U M(F,m+1,d) := atQ(inc,real(W,F,m+1,d,pc))
  let xA : ∀ j, Hom U M(Y,cnt(σ,u,j)+1,β j) := fun j => atQ(inc,real(W,Y,cnt(σ,u,j)+1,β j,pa j))
  let proj : ∀ j, Hom X (OnBase (Ba j)) := Fin.lastCases (motive := fun j => Hom X (OnBase (Ba j))) pr₀ prA
  let kq : Hom U Dp := cmp (cmp w (StackOver.twoFibreProductFst t diag)) kp
  obtain ⟨seed,armS,sumS,⟨v₀,hv₀⟩,vA⟩ := hth.base_over.out
  choose vA hvA using vA
  obtain ⟨vc,uc,cart,hvc,huc⟩ := hproduct.cart
  have sq : Nonempty Cell(U.X,T₂.B;xc.left.vcomp T₂.p,kq.left.vcomp uc.left) := by
    refine ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cC.some.symm T₂.p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) g y.left T₂.p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g Rc.cell ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) g kp.left Rc.base).symm ≪≫ ?_⟩
    exact Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) kq.left (eqToIso huc)
  have baseP : kp.left ≫ Dp.toBase = P.toBase := Over.w kp
  have cellsS := bigJFixed_tail_structure F.over (q+1) t
  have cellsD := bigJFixed_tail_diagonal F.over (q+1) t diag hdiag w
  have cellsV := bigJFixed_tail_values F.over (q+1) t x y b c ht₁ ht₂
  obtain ⟨Jn,hJn,cJ,LY,hLY,LF,Ω,φΩ,hΩ,hrΩ⟩ := bigJFixed_power_target Y F i (q+1)
  obtain ⟨atl⟩ := hDp.1.nonempty_smoothAtlas
  obtain ⟨Jc,hJc,⟨Vc⟩⟩ := bigJFixed_evaluation_transitivity hU.1 hDp.1 bas kq.left Dp.toBase atl
  obtain ⟨atS⟩ := (bas).nonempty_smoothAtlas
  let HU := RelativeDmCotangentPresentation.ofSmoothAtlas (f := U.toBase) hU.1 bas atS
  obtain ⟨μ₂⟩ := T₂.exists_curveModel
  obtain ⟨Θ₂,recov⟩ := bigJFixed_centre_recovery T₂ PF hCF (Iso.refl _)
  obtain ⟨u₀,hu',hu⟩ := bigJFixed_point_section U Tor₁ (MonObj.one (X := Tor₁))
  obtain ⟨sQ,hq,hsQ⟩ := bigJFixed_point_section U Tor₁ z₀
  obtain ⟨Ptot,curveT,rk₀,fam⟩ := whole
  refine (fam hU inc f₀ comm u₀ hu sQ hsQ hq HU).elim fun V₀ rem => ?_
  refine (rem).elim fun hV rem => ?_
  refine (rem).elim fun vT rem => ?_
  refine (rem).elim fun hvT rem => ?_
  refine (rem).elim fun Uw rem => ?_
  refine (rem).elim fun xU rem => ?_
  refine (rem).elim fun wT rem => ?_
  refine (rem).elim fun Ft rem => ?_
  refine (rem).elim fun uo rem => ?_
  refine (rem).elim fun Y₀ rem => ?_
  refine (rem).elim fun Xt rem => ?_
  refine (rem).elim fun Pf rem => ?_
  refine (rem).elim fun Pt' rem => ?_
  refine (rem).elim fun first rem => ?_
  refine (first).elim fun ew firstRest => ?_
  refine (firstRest).elim fun orb mod => ?_
  refine (rem).elim fun hm rem => ?_
  refine (rem).elim fun hψl rem => ?_
  refine (rem).elim fun ht rem => ?_
  refine (rem).elim fun _ rem => ?_
  refine (rem).elim fun hPt rem => ?_
  refine (rem).elim fun _ rem => ?_
  refine (rem).elim fun hPf₀ rem => ?_
  refine (rem).elim fun hp rem => ?_
  refine (rem).elim fun rkT fixedT => ?_
  refine (fixedT J v hv hs R hR hDp kq atl).elim fun pB rem => ?_
  refine (rem).elim fun hf rem => ?_
  refine (rem).elim fun FB rem => ?_
  refine (rem).elim fun HE rem => ?_
  refine (rem).elim fun Tr rem => ?_
  refine (rem).elim fun e₀ rem => ?_
  refine (rem).elim fun compB rem => ?_
  refine (rem).elim fun hFB rem => ?_
  refine (rem).elim fun αf rem => ?_
  refine (rem).elim fun δf rem => ?_
  refine (rem).elim fun φf rem => ?_
  refine (rem).elim fun fix rem => ?_
  refine (rem).elim fun hφ₁ rem => ?_
  refine (rem).elim fun hφ₂ rem => ?_
  refine (rem).elim fun hf₀ hf₁ => ?_
  have centreData := bigJFixed_centre_explicit hU (complexDual Kc(PY,Y)) ptY(z₀,cover) hW act α xc T₂ i μ₂ ℓ hℓ
  refine (centreData).elim fun bc rem => ?_
  refine (rem).elim fun marks ho => ?_
  have hbAll : ∀ (j : Fin (q+1)) V z, valAt(b,V,z) ≫ pr(F.over,q+1,j) =
      valAt((ends j),V,((Over.Hom.left (proj j)).app V).toFunctor.obj z) := by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [proj, Fin.lastCases_last] using hb₀
    | cast j => simpa only [proj, Fin.lastCases_castSucc] using hb j
  have pair := fun j => bigJFixed_join_cells (B := SchPseudofunctor.{0}) cC (cA j) (cI j)
    (evs j) (hcentre j) (cellsV.1 j (proj j) (ends j) (hbAll j)) (cellsV.2 j (centre j) (hc j))
    (cellsD.2.2.1 j) (cellsD.2.2.2 j) (hJn j)
  let ηk := fun j => (pair j).1.some
  let ηa := fun j => (pair j).2.some
  let κ := fun j l => dn[weight j l]
  have hκ : ∀ j l, up[κ j l] = weight j l := by
    intro j l
    unfold κ
    rw [← Finsupp.embDomain_trans_apply]
    exact congrFun Finsupp.embDomain_refl (weight j l)
  have hne : ∀ j, κ j (Fin.last _) ≠ 0 := fun j h => nz j (by rw [← hκ,h]; rfl)
  have armFamily := fun (j : Fin (q+1)) =>
    letI := connected j
    bigJFixed_class_arms (curve j) (models j) PY (Iso.refl Kc(PY,Y)) z₀ (z₁ j) cover
      aY hW act α (F := Ba j) (hJ j) (incl j) (weight j) (line j) (maps j) (O j)
      (F₁ := F.over) PF (sm i.left) Rt.r hCY (blocks j) (Fin.last _) (ends j).left
      (eqToIso (Over.w (ends j))) (evs j).some
  refine (Classical.axiomOfChoice armFamily).elim fun Xa armFamily => ?_
  refine (Classical.axiomOfChoice armFamily).elim fun Na armFamily => ?_
  refine (Classical.axiomOfChoice armFamily).elim fun kk armFamily => ?_
  refine (Classical.axiomOfChoice armFamily).elim fun aa armFamily => ?_
  refine (Classical.axiomOfChoice armFamily).elim fun rkA armFamily => ?_
  have summand := fun j => (armFamily j).1
  have ha := fun j => (armFamily j).2.1
  have armQ := fun j => @(armFamily j).2.2
  have atU := fun j => armQ j hU (wa j) u₀ hu sQ hsQ hq hu' (xA j) (cI j).some HU
    (B := (OnBase (Ba j)).X) (C := (OnBase (Ba j)).X)
    (wa j).left (Pseudofunctor.StrongTrans.id _) (Pseudofunctor.StrongTrans.id _)
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (wa j).left).symm ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) ((wa j).left.vcomp (Pseudofunctor.StrongTrans.id _))).symm)
    (κ j) (hκ j)
  refine (Classical.axiomOfChoice atU).elim fun BA atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun dA atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun bA atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun Ar atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun vi atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun Ya atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun Ca atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun Ta atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun ka atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun Fa atU => ?_
  refine (Classical.axiomOfChoice atU).elim fun Ra atU => ?_
  have model := fun j => (atU j).1
  have law := fun j => (atU j).2.1
  have triA := fun j => (atU j).2.2.1
  have perf := fun j => (atU j).2.2.2.1
  have hTa := fun j => (atU j).2.2.2.2.1
  have hka := fun j => (atU j).2.2.2.2.2.1
  have armIso := fun j => (atU j).2.2.2.2.2.2.1
  have dom := fun j => (atU j).2.2.2.2.2.2.2.1
  have rkY := fun j => (atU j).2.2.2.2.2.2.2.2.1
  have sp := fun j => (atU j).2.2.2.2.2.2.2.2.2.1
  have nat := fun j => (atU j).2.2.2.2.2.2.2.2.2.2.1
  have square := fun j => @(atU j).2.2.2.2.2.2.2.2.2.2.2
  have pieces := bigJFixed_series_pieces i hU.1 T₂.theory.hM T₂.theory.hU (fst(T₂.p,T₂.q))
    T₂.theory.F xc.left hW proj[(T₁).X,Y] act (actFst (G := (T₁).X) YS(Y).toBase)
    ptY(z₀,cover) (complexDual Kc(PY,Y)) α Rt ℓ Jn hJn uB z₀ xU Pf dA Ra hℓ htR hPf₀ sp
  extract_lets -descend Lc₀ Wc e₂ Rcent Aw Fs Ps opA uB' tn ζ at pieces
  refine (pieces).elim fun hPf rem => ?_
  refine (rem).elim fun hPs rem => ?_
  refine (rem).elim fun en rem => ?_
  refine (rem).elim fun act' hQs => ?_
  refine (bigJFixed_class_centre_join i T₂ μ₂ hM PF Rt hU xc e₂ bc
    Jn hJn uB.left (fun j => (u j).castSucc) ηk marks Θ₂ recov).elim fun k₂ rem => ?_
  refine (rem).elim fun hk₂ rem => ?_
  refine (rem).elim fun a₂ rem => ?_
  refine (rem).elim fun ha₂ hqc => ?_
  refine (bigJFixed_centre_lines xc).elim fun E₀ rem => ?_
  refine (rem).elim fun hl hcL => ?_
  refine (bigJFixed_class_complement (B := fun j => OnBase (Ba j)) (fun j => (hJ j).1)
    hX.1 hP.1 hU.1 hM.1 pr₀ prA x.left y.left g wa Na Ca cA armIso).elim fun eM => ?_
  let π₂ : StackInGroupoids.Hom (twoFibreProductStack T₂.p T₂.q) M(F,m+1,d).X := fst(T₂.p,T₂.q)
  let X₂ := (R*(π₂,T₂.theory.hM,T₂.theory.hU)).obj
    ((dmStackDerivedPullback T₂.theory.F (dm F.scheme) T₂.theory.hU).obj (complexDual Kc(PF,F)))
  refine (bigJFixed_sections_perfect T₂ T₂.theory.hM
    (Pseudofunctor.StrongTrans.id (St M(F,m+1,d).X)) hCF).elim fun E₂ rem => ?_
  refine (rem).elim fun i₂ => ?_
  let r₀ := x.left.vcomp pr₀.left
  let rr := fun j => x.left.vcomp (prA j).left
  let t₁ := t.left.vcomp (sm (pullback.fst (schemePower F.over (q+1)).hom (schemePower F.over (q+1)).hom))
  let t₂ := t.left.vcomp (sm (pullback.snd (schemePower F.over (q+1)).hom (schemePower F.over (q+1)).hom))
  have eVal : ∀ j, y.left ≫ value(F,m+1,d,(u j).castSucc) = t₂ ≫ sm pr(F.over,q+1,j) := fun j =>
    (congrArg (fun z => y.left ≫ z) (hcentre j).symm).trans (cellsV.2 j (centre j) (hc j))
  let rc := (dmEtaleDerivedTriangleComparison y.left g xc.left cC.some hP.1 T₂.theory.hM hU.1).app X₂
  have eb₀ : (La.base ≫ seed.base) ≫ (curve (Fin.last q)).theory.b = Dp.toBase := by
    rw [hvc,hv₀]
    exact Over.w (cmp vc v₀)
  have eb : ∀ j : Fin q, (La.base ≫ (armS j).base) ≫ (curve j.castSucc).theory.b = Dp.toBase := fun j => by
    rw [hvc,hvA j]
    exact Over.w (cmp vc (vA j))
  have ebc : Rc.base ≫ T₂.base.toBase = Dp.toBase := by
    rw [huc]
    exact Over.w uc
  have edge : eT.hom = dualPullback (dm Y.scheme) (dm F.scheme) (sm i.left) Kc(PY,Y) ≫
      complexDualMap ((pull(sm i.left,dm Y.scheme,dm F.scheme)).map (Iso.refl Kc(PY,Y)).inv) := by
    rw [Iso.refl_inv,CategoryTheory.Functor.map_id,complexDualMap_id,Category.comp_id,heT]
  refine (bigJFixed_class_arm_squares
    (Bk := fun j => OnBase (Ba j)) (Fv := F) (Yv := Y) (P := P.X) (B := U) (A := X) (X := Xa)
    (fun j => (hJ j).1) PF (fun j => (ends j).left) aa hP.1 hU.1 pr₀ prA x.left t₁
    (eqToIso (cellsV.1 (Fin.last q) pr₀ (ends (Fin.last q)) hb₀))
    (fun j => eqToIso (cellsV.1 j.castSucc (prA j) (ends j.castSucc) (hb j)))
    g uB.left (fun j => eqToIso (cellsD.2.2.1 j)) i (complexDual Kc(PY,Y)) Rt Jn hJn wa
    (fun j => (xA j).left.vcomp ev(Y,cnt(σ,u,j)+1,β j,𝟙 Y.over,Fin.last _))
    (fun j => bA j (Fin.last _)) Ra cA ηa nat (fun j => @square j)).elim fun Z rem => ?_
  refine (rem).elim fun zSeed rem => ?_
  refine (rem).elim fun zArm rem => ?_
  refine (rem).elim fun wArm rem => ?_
  refine (rem).elim fun hwl rem => ?_
  refine (rem).elim fun hwc rem => ?_
  refine (rem).elim fun ra hqa => ?_
  refine (bigJFixed_tail_duals
    hP.1 hU.1 g (hJ (Fin.last q)).1 r₀ (summand (Fin.last q))
    (R := fun j : Fin q => (OnBase (Ba j.castSucc)).X) (fun j => (hJ j.castSucc).1)
    rr (fun j => summand j.castSucc) T₂.theory.hM y.left (X₂ := X₂)
    ⟨X₂,⟨Retract.refl X₂⟩,E₂,⟨(dmDerivedPullbackIdentityIso _ T₂.theory.hM).symm.app X₂ ≪≫ i₂⟩⟩ Z zSeed zArm).elim fun first rem => ?_
  refine (first).elim fun c₀ hc₀ => ?_
  refine (rem).elim fun first rem => ?_
  refine (first).elim fun ca hca => ?_
  refine (rem).elim fun first rem => ?_
  refine (first).elim fun c₂ hc₂ => ?_
  refine (rem).elim fun hZ₁ hZ₂ => ?_
  have arm := bigJFixed_class_boundary (B := fun j => OnBase (Ba j)) hJ (fun j => (curve j).theory.hB_dim)
    maps O th₀ hth hU.1 bas HU x kp La vc hvc g kq rfl wa cA (fun j => (Ar j).m) dom
  have data := @bigJFixed_class_rank_data q Y F i z₀ PY PF Rt cover aY hW act α ℓ hℓ m h
    u σ d β total W pc pa gl tag lift glued Ba hJ curve maps ends incl weight line rankL T₂ μ₂
    U Z₀ hpt m₁ m₀ hZ₀ p₀ f₀ F₀ inc wa cI R₀ ιf ψ comm Ptot curveT rk₀ @fam @test κ hκ Xa Na aa rkA @armQ
  let EA := fun j l => PB (wa j).left (PB (Pseudofunctor.StrongTrans.id _)
    (PB (Pseudofunctor.StrongTrans.id _) (line j l)))
  let rA' := fun j l (R : CommRingCat.{0}) (y : (St U.X).obj ⟨op (Spec R)⟩) =>
    (Scheme.Γ.map (((U.toBase.vcomp (schemeStackMap z₀.left)).app
      ⟨op (Spec R)⟩).toFunctor.obj y).down.as.op) (splitTorusMonomial base (κ j l))
  have hbL : ∀ j l x t, ((EA j l).pullback x).rank t = 1 := fun j l =>
    stackFiniteLocallyFree_pullback_rank (wa j).left _ 1
      (stackFiniteLocallyFree_pullback_rank (Pseudofunctor.StrongTrans.id _) _ 1
        (stackFiniteLocallyFree_pullback_rank (Pseudofunctor.StrongTrans.id _) _ 1 (rankL j l)))
  have joined := bigJFixed_class_join tgt(cover) PY (Iso.refl Kc(PY,Y)) hCY z₀ hz₀ ptY(z₀,cover)
    hW act α i u σ d β total W pc pa gl tag lift glued degree free fixed hU inc
    (fun j => κ j (Fin.last _)) rk₀ rkA @data HU u₀ hu hu'
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) (@test U hU gp u₀ hu hu' sQ hsQ hq)
    _ BA _ dA bc bA E₀ EA rA' Ar ho hl model (fun _ => rfl) hcL hbL hne Ptot curveT hV vT hvT
    Uw xU wT Ft ew orb mod ℓ hℓ tn ηk ηa en act' ζ triA vi (fun j => (law j).1) (fun j => (law j).2)
    perf Ta hTa ka hka uo Pf Pt' hm hψl ht hPt hPf₀ hp rkT rkY
  refine joined.elim fun resC hj => hj.elim fun resA hj => hj.elim fun C hj => ?_
  extract_lets -descend Bi res parts Yi va Ti Aw' opA' opZ bw cw rw at hj
  refine (hj).elim fun hn rem => ?_
  refine (rem).elim fun hbw rem => ?_
  refine (rem).elim fun hcw rem => ?_
  refine (rem).elim fun hser rem => ?_
  refine (rem).elim fun hs' rem => ?_
  refine (rem).elim fun hone rem => ?_
  refine (rem).elim fun _ rem => ?_
  refine (rem).elim fun horig rem => ?_
  refine (rem).elim fun tri rem => ?_
  refine (rem).elim fun huo rem => ?_
  refine (rem).elim fun hvi rem => ?_
  refine (rem).elim fun hvm rem => ?_
  refine (rem).elim fun hH rem => ?_
  refine (rem).elim fun _ rem => ?_
  refine (rem).elim fun hY rem => ?_
  refine (rem).elim fun lines rem => ?_
  refine (rem).elim fun hL rem => ?_
  refine (rem).elim fun _ rem => ?_
  refine (rem).elim fun hti rem => ?_
  refine (rem).elim fun hr rem => ?_
  refine (rem).elim fun hT₀ rem => ?_
  refine (rem).elim fun _ rem => ?_
  refine (rem).elim fun hpl rem => ?_
  refine (rem).elim fun hum rem => ?_
  refine (rem).elim fun _ endJoin => ?_
  refine (endJoin eM).elim fun jY rem => ?_
  refine (rem).elim fun hjl hbk => ?_
  refine bigJFixed_positive_tail
    (hC₀ := hJ (Fin.last q))
    (hR := fun j => hJ j.castSucc)
    (hA₀ := (curve (Fin.last q)).theory.hB_dim)
    (hA := fun j => (curve j.castSucc).theory.hB_dim)
    (th := { th₀ with seed := seed, arm := armS, sum := sumS })
    (hP := hP)
    (hB := hU)
    (hD := hDp)
    (k := kp)
    (G := Gp)
    (x := x.left)
    (y := y.left)
    (L := La)
    (Rc := Rc)
    (h := hsum)
    (V₂ := DerivedCategory.Q.obj T₂.theory.pot.resolution)
    (M₂ := 0)
    (k₂ := k₂)
    (iv := i)
    (PY := PY)
    (PF := PF)
    (ci := ci)
    (Pc := Pc)
    (hPc := hPc)
    (BY := Kc(PY,Y))
    (hBY := hCY)
    (φY := Iso.refl _)
    (hKF := hCF)
    (eT := eT)
    (Rt := Rt)
    (hRti := hRti)
    (hRtr := hRtr)
    (Jn := Jn)
    (hk := hJn)
    (LY := LY)
    (LF := LF)
    (cJ := cJ)
    (Kx := LY.cotangentObject (dm (schemePower Y.over (q+1)).left) bas)
    (hKx := hLY)
    (φX := Iso.refl _)
    (φ := φΩ)
    (u := uB.left)
    (t := t₁)
    (t₂ := t₂)
    (e := eqToIso (cellsS.1.trans baseP.symm))
    (ei := fun j => eqToIso ((cellsS.2.2.1 j).trans baseP.symm))
    (V₀ := complexDual (Xa (Fin.last q)))
    (M₀ := Na (Fin.last q))
    (X₀ := Xa (Fin.last q))
    (k₀ := kk (Fin.last q))
    (Θ₀ := Iso.refl _)
    (ev₀ := (ends (Fin.last q)).left)
    (dt₀ := eqToIso ((Over.w (ends (Fin.last q))).trans (Over.w (maps (Fin.last q))).symm))
    (a₀ := aa (Fin.last q))
    (h₀ := ha (Fin.last q) _)
    (ε₀ := eqToIso (cellsV.1 (Fin.last q) pr₀ (ends (Fin.last q)) hb₀))
    (β₀ := eqToIso eb₀)
    (Z := Z)
    (z₀ := zSeed)
    (c₀ := c₀)
    (hc₀ := hc₀)
    (V := fun j => complexDual (Xa j.castSucc))
    (N := fun j => Na j.castSucc)
    (X := fun j => Xa j.castSucc)
    (kk := fun j => kk j.castSucc)
    (Θ := fun j => Iso.refl _)
    (ev := fun j => (ends j.castSucc).left)
    (dt := fun j => eqToIso ((Over.w (ends j.castSucc)).trans (Over.w (maps j.castSucc)).symm))
    (a := fun j => aa j.castSucc)
    (ha := fun j => ha j.castSucc _)
    (εr := fun j => eqToIso (cellsV.1 j.castSucc (prA j) (ends j.castSucc) (hb j)))
    (β := fun j => eqToIso (eb j))
    (z := zArm)
    (c := ca)
    (hc := hca)
    (X₂ := X₂)
    (Θ₂ := Θ₂)
    (c₂ := c₂)
    (hc₂ := hc₂)
    (d₀ := T₂.base.toBase)
    (βc := eqToIso ebc)
    (e₂ := eqToIso (cellsS.2.1.trans baseP.symm))
    (ei₂ := fun j => eqToIso ((cellsS.2.2.2 j).trans baseP.symm))
    (mk := fun j => value(F,m+1,d,(u j).castSucc))
    (dt₂ := fun j => (ha₂ (u j).castSucc).choose)
    (εc := fun j => eqToIso (eVal j))
    (a₂ := fun j => a₂ (u j).castSucc)
    (ha₂ := fun j => (ha₂ (u j).castSucc).choose_spec)
    (w := wArm)
    (hwl := hwl)
    (hwc := hwc)
    (g := g)
    (ε₁ := eqToIso cellsD.1)
    (ε₂ := eqToIso cellsD.2.1)
    (η₁ := fun j => eqToIso (cellsD.2.2.1 j))
    (η₂ := fun j => eqToIso (cellsD.2.2.2 j))
    (hZ₁ := hZ₁)
    (hZ₂ := hZ₂)
    (hΩ := hΩ)
    (hcΩ := hrΩ _ _)
    (Uw := Uw)
    (Y₀ := Y₀)
    (Aw := Aw)
    (opU := xU - 𝟙 Uw)
    (opA := opA)
    (opZ := opZ)
    (rw := rw)
    (bw := bw)
    (cw := cw)
    (weight := hn)
    (Fs := Fs)
    (Pf := Pf)
    (Ps := Ps)
    (hPf := hPf)
    (hPs := hPs)
    (hQs := hQs)
    (hbw := hbw)
    (hcw := hcw)
    (ra := ra)
    (rc := rc)
    (hqa := hqa)
    (hqc := fun j => hqc j hP.1 y.left g cC.some (t₂.vcomp (sm pr(F.over,q+1,j))) (eqToIso (eVal j)) (eqToIso (cellsD.2.2.2 j)))
    (hpt := hpt)
    (hZ₀ := hZ₀)
    (p₀ := p₀)
    (f₀ := f₀)
    (F₀ := F₀)
    (q := kq)
    (P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := kq.left) hU.1 hDp.1 atl)
    (hq := rfl)
    (pB := pB)
    (hf := hf)
    (FB := FB)
    (HE := HE)
    (Tr := Tr)
    (e₀ := e₀)
    (comp := compB)
    (H := HU)
    (Is := Fin 1 →₀ ℤ)
    (Bi := Bi)
    (Dp := parts)
    (Ft := Ft)
    (sI := fun ι X => derivedUnitAction (Z := U.X) (dmMonomialEndo (U.toBase.vcomp (sm z₀.left)) ι) X)
    (Lc := _)
    (res := res)
    (pr := properU)
    (hser := hser)
    (ι₀ := 0)
    (hs := @hs')
    (hone := hone)
    (hm := hm)
    (mc := m+1)
    (βm := d)
    (xc := xc)
    (bc := bc)
    (horig := horig)
    (T₂ := T₂)
    (μ₂ := μ₂)
    (hAb := th₀.hD)
    (dim := dim)
    (vc := vc)
    (uc₂ := uc)
    (cart₂ := cart)
    (sq := sq)
    (Jc := Jc)
    (Vc := Vc)
    (hJc := hJc)
    (arm := arm)
    (ιr := GeometricPoint U.X)
    (rk := fun x => bigJFixed_point_rank hU.1 x)
    (laws := bigJFixed_point_rank_law hU.1)
    (detect := bigJFixed_point_rank_detect hU.1)
    (tri := tri)
    (uo := uo)
    (hu := huo)
    (vi := va)
    (hvi := hvi)
    (hvm := hvm)
    (hH := hH)
    (hPt := hPt)
    (hY := hY)
    (hl := lines)
    (hL := hL)
    (kc := 2)
    (Xt := Xt)
    (Pt' := Pt')
    (Yi := Yi)
    (Ti := Ti)
    (hp := hp)
    (hti := hti)
    (hr := hr)
    (hT₀ := hT₀)
    (xU := xU)
    (hψl := hψl)
    (hpl := hpl)
    (hum := hum)
    (hPf₀ := hPf₀)
    (jY := jY)
    (hjl := hjl)
    (Af := DerivedCategory.Q.obj FB.resolution)
    (eA := Iso.refl _)
    (αf := αf)
    (δf := δf)
    (fix := fix)
    (φf := φf)
    (hφ₁ := hφ₁)
    (hφ₂ := hφ₂)
    (hf₀ := hf₀)
    (hf₁ := hf₁ _ rfl)
    (hz := FB.isZero_homology_of_ne 1 (by decide) (by decide))
    (emb := fun j => (u j).castSucc)
    (ηk := ηk)
    (hbk := hbk)
    (heT := edge)

end HodgeAtoms
