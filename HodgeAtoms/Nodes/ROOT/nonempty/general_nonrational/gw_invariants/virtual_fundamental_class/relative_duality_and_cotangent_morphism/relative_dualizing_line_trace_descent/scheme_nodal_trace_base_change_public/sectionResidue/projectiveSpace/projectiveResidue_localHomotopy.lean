module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.koszulChartHomotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.koszulChartHomotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.localHomotopy.chartKoszulEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.localHomotopy.koszulGen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.quotient.api
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))


open CategoryTheory.Limits TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pushforward pullbackObjUnitIso pullbackPushforwardAdjunction)
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))

private def openPullbackInv {P : Scheme.{u}} {A : CommRingCat.{u}} (a : Spec A ⟶ P)
    [IsOpenImmersion a] (N : P.Modules) :
    Γ((Scheme.Modules.pullback a).obj N, ⊤) →+ Γ(N, a ''ᵁ ⊤) where
  toFun x := (N.restrictAppIso a ⊤).hom (((Scheme.Modules.restrictFunctorIsoPullback a).inv.app N).app ⊤ x)
  map_zero' := by simp
  map_add' x y := by simp

private theorem openPullbackInv_pullbackSectionsLE {P : Scheme.{u}} {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] (N : P.Modules) (s : Γ(N, a ''ᵁ ⊤)) :
    openPullbackInv a N (a.pullbackSectionsLE N (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge s) = s := by
  dsimp only [openPullbackInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv]
  have h1 : (((Scheme.Modules.restrictFunctorIsoPullback a).inv.app N).app ⊤)
      ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app N).app ⊤)
        ((N.restrictAppIso a ⊤).inv s)) = (N.restrictAppIso a ⊤).inv s := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [h1, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]

private theorem pullbackSectionsLE_openPullbackInv {P : Scheme.{u}} {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] (N : P.Modules) (x : Γ((Scheme.Modules.pullback a).obj N, ⊤)) :
    a.pullbackSectionsLE N (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge (openPullbackInv a N x) = x := by
  dsimp only [openPullbackInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv]
  have h1 : (N.restrictAppIso a ⊤).inv ((N.restrictAppIso a ⊤).hom
      (((Scheme.Modules.restrictFunctorIsoPullback a).inv.app N).app ⊤ x)) =
      ((Scheme.Modules.restrictFunctorIsoPullback a).inv.app N).app ⊤ x := by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  rw [h1, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

private theorem openPullbackInv_naturality {P : Scheme.{u}} {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] {N₁ N₂ : P.Modules} (f : N₁ ⟶ N₂)
    (x : Γ((Scheme.Modules.pullback a).obj N₁, ⊤)) :
    openPullbackInv a N₂ (((Scheme.Modules.pullback a).map f).app ⊤ x) =
      f.app (a ''ᵁ ⊤) (openPullbackInv a N₁ x) := by
  conv_lhs => rw [← pullbackSectionsLE_openPullbackInv a N₁ x]
  rw [Scheme.Hom.pullbackSectionsLE_naturality, openPullbackInv_pullbackSectionsLE]

private theorem openPullbackInv_smul {P : Scheme.{u}} {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] (N : P.Modules) (r : A)
    (x : Γ((Scheme.Modules.pullback a).obj N, ⊤)) :
    openPullbackInv a N ((Scheme.ΓSpecIso A).inv r • x) =
      affineChartSection a r • openPullbackInv a N x := by
  have hscalar : a.appLE (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge (affineChartSection a r) =
      (Scheme.ΓSpecIso A).inv r := by
    rw [affineChartSection_eq, ← Scheme.Hom.appIso_hom']
    simp only [Iso.trans_inv, ConcreteCategory.comp_apply]
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  have h1 : a.pullbackSectionsLE N (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
      (affineChartSection a r • openPullbackInv a N x) = (Scheme.ΓSpecIso A).inv r • x := by
    rw [map_smulₛₗ, hscalar, pullbackSectionsLE_openPullbackInv]
  rw [← h1, openPullbackInv_pullbackSectionsLE]

private theorem toOpen_smul_eq {A : CommRingCat.{u}} (N : ModuleCat.{u} A) (r : A) (x : N) :
    (show Γ(tilde N, ⊤) from tilde.toOpen N ⊤ (r • x)) =
      (Scheme.ΓSpecIso A).inv r • (show Γ(tilde N, ⊤) from tilde.toOpen N ⊤ x) :=
  (tilde.toOpen N ⊤).hom.map_smul r x

private theorem single_chain_comp_f {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
    [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject C₃]
    (F : C₁ ⥤ C₂) [F.PreservesZeroMorphisms]
    (G : C₃ ⥤ C₂) [G.PreservesZeroMorphisms]
    (k : ℤ) {K : CochainComplex C₁ ℤ} {I : CochainComplex C₃ ℤ}
    {M : C₁} {N : C₃}
    (α : K ⟶ (CochainComplex.singleFunctor C₁ k).obj M)
    (β : F.obj M ⟶ G.obj N)
    (γ : (CochainComplex.singleFunctor C₃ k).obj N ⟶ I) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) k).app M).hom ≫
      (CochainComplex.singleFunctor C₂ k).map β ≫
      ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) k).app N).inv ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map γ).f k =
      F.map (α.f k ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k M).hom) ≫
        β ≫ G.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k N).inv ≫ γ.f k) := by
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Iso.app_hom, Iso.app_inv,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  change F.map (α.f k) ≫ (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k M).hom ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k (F.obj M)).inv) ≫
      ((HomologicalComplex.single C₂ (ComplexShape.up ℤ) k).map β).f k ≫
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k (G.obj N)).hom ≫
        G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k N).inv) ≫
      G.map (γ.f k) = _
  rw [HomologicalComplex.single_map_f_self]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

private theorem fin_strictMono_eq_id {n : ℕ} (s : Fin n → Fin n) (hs : StrictMono s) : s = id := by
  funext i
  have hsum : ∑ j : Fin n, (s j : ℕ) = ∑ j : Fin n, (j : ℕ) :=
    Fintype.sum_equiv (Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs.injective))
      (fun j => (s j : ℕ)) (fun j => (j : ℕ)) (fun _ => rfl)
  have hle : ∀ j : Fin n, (j : ℕ) ≤ (s j : ℕ) := fun j => hs.id_le j
  have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum.symm i (Finset.mem_univ i)
  exact Fin.ext heq.symm

/-- On the affine Koszul chart of a projective section with weakly regular equations and quotient isomorphic to the base, the chain representative into a bounded below injective resolution yields the chart homotopy with the differential wedge as frame. -/
theorem projectiveResidue_localHomotopy {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (ρ : R[σ].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R M), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))))
    (A : CommRingCat.{u}) (g : Fin n → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
      (k : V[A, g] ⟶ Spec (CommRingCat.of R)) (sq : IsPullback k quot[A, g] σ a)
      (t : (Scheme.Modules.pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A A))
    (hk : IsIso k)
    (hg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g))
    (ht : IsFrameOfSection a t ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g)))
    (hρ : IsKoszulTraceDegreeZero σ _ _ (by omega) ρ g a k sq (structureSheafFrame k) t)
    (I : CochainComplex (Proj (homogeneousSubmodule R M)).Modules ℤ) (e : (K[(Proj (homogeneousSubmodule R M)), -(n : ℤ)]).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ⟶ I)
    (he : QuasiIso e)
    (φ : (K[(Proj (homogeneousSubmodule R M)), 0]).obj ((pushforward σ).obj O[(Spec (CommRingCat.of R))]) ⟶ I)
    (hi : ∀ i, Injective (I.X i)) (hb : ∀ i, i < -(n : ℤ) → IsZero (I.X i))
    (hφ : DerivedCategory.Q.map φ = DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ)
          (ComplexShape.up ℤ) 0).app O[(Spec (CommRingCat.of R))]).inv) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit σ).app ((K[(Spec (CommRingCat.of R)), 0]).obj O[(Spec (CommRingCat.of R))]) ≫ ρ ≫ DerivedCategory.Q.map e) :
    koszulChartHomotopy (T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) (a ''ᵁ ⊤) (fun i => affineChartSection a (g i))
      ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g)) e ((K[(Proj (homogeneousSubmodule R M)), 0]).map ((pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom) ≫ φ) := by
  let _ := hσ
  cases A with | of A_ring =>
  let A : CommRingCat.{u} := CommRingCat.of A_ring
  have : IsIso k := hk
  let P := Proj (homogeneousSubmodule R M)
  let S := Spec (CommRingCat.of R)
  let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
  let w : Γ(T, a ''ᵁ ⊤) :=
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
      (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g)
  let F := tilde.functor A
  have : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  let I_id := Ideal.span (Set.range (dotProductEquiv A_ring (Fin n) g))
  let B := A_ring ⧸ I_id
  let q_hom : A ⟶ CommRingCat.of B := CommRingCat.ofHom (Ideal.Quotient.mk I_id)
  let L' := ModuleCat.of B (ULift.{u} B)
  let B' : ModuleCat.{u} A := (ModuleCat.restrictScalars q_hom.hom).obj L'
  let A' : ModuleCat.{u} A := ModuleCat.of A A
  let K_X : CochainComplex (Spec A).Modules ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (koszulCochain g)
  let I_X : CochainComplex (Spec A).Modules ℤ :=
    ((Scheme.Modules.pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  -- Step 1: obtain the Koszul top-evaluation map and derived-category equality on Spec A
  obtain ⟨q_mod, hq_top, hQ_eq⟩ := openChart_koszul_Q_eq σ T ρ g a k sq t hρ I e φ hφ
  let OS : S.Modules := O[S]
  let OP : P.Modules := O[P]
  let φ_K : K_X ⟶ I_X :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (koszulCochainAug g) ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app B').hom ≫
      (K[Spec A, 0]).map (openChartQuotientIso σ g a k sq.w).hom ≫
      ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback a) (ComplexShape.up ℤ) 0).app
        ((pushforward σ).obj OS)).inv ≫
      ((Scheme.Modules.pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map φ
  let t_inv : F.obj A' ⟶ (Scheme.Modules.pullback a).obj T := t.inv
  let e_K : K_X ⟶ I_X :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map q_mod ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-(n : ℤ))).app A').hom ≫
      (K[Spec A, -(n : ℤ)]).map t_inv ≫
      ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback a) (ComplexShape.up ℤ) (-(n : ℤ))).app T).inv ≫
      ((Scheme.Modules.pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map e
  -- Step 2: I_X is bounded below injective, hence K-injective, giving a chain homotopy φ_K ~ e_K
  have : ∀ i : ℤ, Injective (I_X.X i) := fun i => by
    have := hi i
    exact Scheme.Modules.injective_pullback_obj_of_isOpenImmersion a (I.X i)
  have : I_X.IsStrictlyGE (-(n : ℤ)) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi_lt
    exact (Scheme.Modules.pullback a).map_isZero (hb i hi_lt)
  have : I_X.IsKInjective := CochainComplex.isKInjective_of_injective I_X (-(n : ℤ))
  have hQh_eq : DerivedCategory.Qh.map ((HomotopyCategory.quotient (Spec A).Modules (.up ℤ)).map φ_K) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient (Spec A).Modules (.up ℤ)).map e_K) := by
    rw [← cancel_mono ((DerivedCategory.quotientCompQhIso (Spec A).Modules).hom.app I_X),
      DerivedCategory.quotientCompQhIso_hom_naturality,
      DerivedCategory.quotientCompQhIso_hom_naturality]
    exact congrArg _ hQ_eq
  have hK_eq : (HomotopyCategory.quotient (Spec A).Modules (.up ℤ)).map φ_K =
      (HomotopyCategory.quotient (Spec A).Modules (.up ℤ)).map e_K :=
    (CochainComplex.IsKInjective.Qh_map_bijective _ I_X).injective hQh_eq
  let h : Homotopy φ_K e_K := HomotopyCategory.homotopyOfEq φ_K e_K hK_eq
  -- Step 3: evaluate h on ordered exterior generators and transport back via openPullbackInv
  let ω (p : ℕ) (s : Fin p → Fin n) : (koszulCochain g).X (-(p : ℤ)) :=
    (koszulCochainXIso g (k := p) (n := -(p : ℤ)) rfl).inv
      (exteriorPower.ιMulti A_ring p (fun k => Pi.single (s k) (1 : A_ring)))
  let gen (p : ℕ) (s : Fin p → Fin n) : Γ(K_X.X (-(p : ℤ)), ⊤) :=
    tilde.toOpen ((koszulCochain g).X (-(p : ℤ))) ⊤ (ω p s)
  let H (p : ℕ) (s : Fin p → Fin n) : Γ(I.X (-(p : ℤ) - 1), a ''ᵁ ⊤) :=
    openPullbackInv a (I.X (-(p : ℤ) - 1))
      ((h.hom (-(p : ℤ)) (-(p : ℤ) - 1)).app ⊤ (gen p s))
  have app_comp_apply : ∀ {X : Scheme.{u}} {M₁ M₂ M₃ : X.Modules} (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃)
      (U : X.Opens) (x : Γ(M₁, U)), (f₁ ≫ f₂).app U x = f₂.app U (f₁.app U x) :=
    fun _ _ _ _ => rfl
  have app_add_apply : ∀ {X : Scheme.{u}} {M₁ M₂ : X.Modules} (f₁ f₂ : M₁ ⟶ M₂)
      (U : X.Opens) (x : Γ(M₁, U)), (f₁ + f₂).app U x = f₁.app U x + f₂.app U x :=
    fun _ _ _ _ => rfl
  have app_neg_apply : ∀ {X : Scheme.{u}} {M₁ M₂ : X.Modules} (f₁ : M₁ ⟶ M₂)
      (U : X.Opens) (x : Γ(M₁, U)), (-f₁).app U x = -(f₁.app U x) :=
    fun _ _ _ => rfl
  have app_zero_apply : ∀ {X : Scheme.{u}} {M₁ M₂ : X.Modules}
      (U : X.Opens) (x : Γ(M₁, U)), (0 : M₁ ⟶ M₂).app U x = 0 :=
    fun _ _ => rfl
  -- Helper computations for φ_K at 0 and e_K at -n
  let u₀ : OP ⟶ (pushforward σ).obj OS :=
    (pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom
  let u : OP ⟶ I.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 OP).inv ≫
      ((K[P, 0]).map u₀ ≫ φ).f 0
  let v : T ⟶ I.X (-(n : ℤ)) :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫ e.f (-(n : ℤ))
  let one : Γ(OP, a ''ᵁ ⊤) := (1 : P.presheaf.obj (op (a ''ᵁ ⊤)))
  have hu_eq : u = u₀ ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((pushforward σ).obj OS)).inv ≫ φ.f 0 := by
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 OP).inv ≫
        ((HomologicalComplex.single P.Modules (ComplexShape.up ℤ) 0).map u₀).f 0 ≫ φ.f 0 = _
    rw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hφK_0 : ∀ s : Fin 0 → Fin n,
      openPullbackInv a (I.X 0) ((φ_K.f 0).app ⊤ (gen 0 s)) =
        u.app (a ''ᵁ ⊤) one := by
    intro s
    have hcomp : φ_K.f 0 = F.map ((koszulCochainAug g).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B').hom) ≫
        (openChartQuotientIso σ g a k sq.w).hom ≫
        (Scheme.Modules.pullback a).map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((pushforward σ).obj OS)).inv ≫ φ.f 0) :=
      single_chain_comp_f F (Scheme.Modules.pullback a) 0 (koszulCochainAug g)
        (openChartQuotientIso σ g a k sq.w).hom φ
    rw [hcomp, app_comp_apply, app_comp_apply]
    have h1 : (F.map ((koszulCochainAug g).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B').hom)).app ⊤ (gen 0 s) =
        tilde.toOpen B' ⊤ (ULift.up (1 : B)) := by
      have haug0 : ((koszulCochainAug g).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B').hom) (ω 0 s) =
          ULift.up (1 : B) := koszulCochainAug_f_zero_ιMulti g s
      change ((tilde.map ((koszulCochainAug g).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B').hom)).val.app (op ⊤))
        (tilde.toOpen ((koszulCochain g).X 0) ⊤ (ω 0 s)) = _
      rw [tilde_map_val_app_toOpen, haug0]
    rw [h1, openChartQuotientIso_hom_toOpen_one σ g a k sq.w, ← app_comp_apply,
      ← Functor.map_comp]
    change openPullbackInv a (I.X 0)
      (((Scheme.Modules.pullback a).map
        (u₀ ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((pushforward σ).obj OS)).inv ≫ φ.f 0)).app ⊤
        (a.pullbackSectionsLE OP (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one)) = _
    rw [← hu_eq, Scheme.Hom.pullbackSectionsLE_naturality,
      openPullbackInv_pullbackSectionsLE]
  have heK_top : openPullbackInv a (I.X (-(n : ℤ)))
      ((e_K.f (-(n : ℤ))).app ⊤ (gen n id)) =
      ((-1 : ℤ) ^ (n * (n - 1) / 2)) • v.app (a ''ᵁ ⊤) w := by
    have hcomp : e_K.f (-(n : ℤ)) = F.map (q_mod.f (-(n : ℤ)) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) A').hom) ≫
        t_inv ≫ (Scheme.Modules.pullback a).map v :=
      single_chain_comp_f F (Scheme.Modules.pullback a) (-(n : ℤ)) q_mod t_inv e
    rw [hcomp, app_comp_apply, app_comp_apply]
    have htop : (q_mod.f (-(n : ℤ)) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) A').hom) (ω n id) =
        ((-1 : ℤ) ^ (n * (n - 1) / 2)) • (1 : A) := by
      have ht0 := koszulTopValue_def g q_mod
      rw [hq_top] at ht0
      have ht1 : ((q_mod.f (-(n : ℤ)) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) A').hom)) (ω n id) =
          (-1 : A) ^ (n * (n - 1) / 2) := ht0.symm
      rw [ht1]
      simp [zsmul_eq_mul]
    let x1 : Γ(F.obj A', ⊤) := tilde.toOpen A' ⊤ (1 : A)
    have h1 : (F.map (q_mod.f (-(n : ℤ)) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) A').hom)).app ⊤ (gen n id) =
        ((-1 : ℤ) ^ (n * (n - 1) / 2)) • x1 := by
      change ((tilde.map (q_mod.f (-(n : ℤ)) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) A').hom)).val.app (op ⊤))
        (tilde.toOpen ((koszulCochain g).X (-(n : ℤ))) ⊤ (ω n id)) = _
      rw [tilde_map_val_app_toOpen, htop, map_zsmul]
      rfl
    have ht_inv : t_inv.app ⊤ x1 =
        a.pullbackSectionsLE T (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w := by
      have hframe : t.hom.app ⊤ (a.pullbackSectionsLE T (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w) =
          x1 := (isFrameOfSection_iff a t w).mp ht
      rw [← hframe]
      change (t.hom ≫ t.inv).app ⊤ _ = _
      rw [Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    rw [h1, map_zsmul, ht_inv, map_zsmul, map_zsmul,
      Scheme.Hom.pullbackSectionsLE_naturality, openPullbackInv_pullbackSectionsLE]
  -- Now prove koszulChartHomotopy via koszulChartHomotopy_iff
  refine (koszulChartHomotopy_iff (a ''ᵁ ⊤) (fun i => affineChartSection a (g i)) w e
    ((K[P, 0]).map u₀ ≫ φ)).mpr ?_
  refine ⟨H, ?_, ?_, ?_⟩
  · -- Top H vanishes because I.X (-n - 1) is zero
    intro s
    have : Subsingleton Γ(I.X (-(n : ℤ) - 1), a ''ᵁ ⊤) :=
      (Scheme.Modules.isZero_iff_subsingleton_sections (I.X (-(n : ℤ) - 1))).mp
        (hb (-(n : ℤ) - 1) (by omega)) (a ''ᵁ ⊤)
    exact Subsingleton.elim _ _
  · -- Degree 0 equation
    intro s
    have hcomm := h.comm 0
    have hd0 : dNext 0 h.hom = 0 := by
      rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
      have hz : IsZero (K_X.X 1) :=
        F.map_isZero (koszulCochain_isZero_pos g 1 (by omega))
      rw [hz.eq_of_tgt (K_X.d 0 1) 0, Limits.zero_comp]
    have hp0 : prevD 0 h.hom =
        h.hom (-((0 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ) - 1) ≫ I_X.d (-((0 : ℕ) : ℤ) - 1) 0 :=
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-((0 : ℕ) : ℤ) - 1) 0 by simp)
    rw [hd0, zero_add, hp0] at hcomm
    have happ := congrArg (fun f : K_X.X 0 ⟶ I_X.X 0 =>
      openPullbackInv a (I.X 0) (f.app ⊤ (gen 0 s))) hcomm
    rw [app_add_apply, map_add, hφK_0 s] at happ
    refine happ.trans ?_
    congr 1
    · -- prevD term
      rw [app_comp_apply]
      exact openPullbackInv_naturality a (I.d (-((0 : ℕ) : ℤ) - 1) 0) _
    · -- e_K term at degree 0
      by_cases hn : n = 0
      · subst hn
        have hs : s = id := funext fun x => x.elim0
        subst hs
        simpa [v] using heK_top
      · simp only [hn, dite_false]
        have hz : IsZero (((K[Spec A, -(n : ℤ)]).obj (F.obj A')).X 0) :=
          HomologicalComplex.isZero_single_obj_X _ (-(n : ℤ)) _ 0 (by omega)
        have he0 : e_K.f 0 = 0 := by
          simp only [e_K, HomologicalComplex.comp_f]
          rw [hz.eq_of_src (((K[Spec A, -(n : ℤ)]).map t_inv).f 0) 0]
          simp
        rw [he0, app_zero_apply, map_zero]
  · -- Positive degree q + 1 equation
    intro q s hs
    have hcomm := h.comm (-((q + 1 : ℕ) : ℤ))
    have hφ0 : φ_K.f (-((q + 1 : ℕ) : ℤ)) = 0 := by
      have hz : IsZero (F.obj (((CochainComplex.singleFunctor (ModuleCat.{u} A_ring) 0).obj B').X
          (-((q + 1 : ℕ) : ℤ)))) :=
        F.map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 _ (-((q + 1 : ℕ) : ℤ)) (by omega))
      dsimp only [φ_K]
      rw [HomologicalComplex.comp_f]
      rw [hz.eq_of_tgt (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (koszulCochainAug g)).f _) 0,
        Limits.zero_comp]
    have hd_eq : dNext (-((q + 1 : ℕ) : ℤ)) h.hom =
        K_X.d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)) ≫ h.hom (-(q : ℤ)) (-((q + 1 : ℕ) : ℤ)) :=
      dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)) by dsimp; omega)
    have hp_eq : prevD (-((q + 1 : ℕ) : ℤ)) h.hom =
        h.hom (-((q + 1 : ℕ) : ℤ)) (-((q + 1 : ℕ) : ℤ) - 1) ≫
          I_X.d (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ)) :=
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ)) by
        dsimp; omega)
    rw [hφ0, hd_eq, hp_eq] at hcomm
    have hneg : -(K_X.d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)) ≫ h.hom (-(q : ℤ)) (-((q + 1 : ℕ) : ℤ))) =
        (h.hom (-((q + 1 : ℕ) : ℤ)) (-((q + 1 : ℕ) : ℤ) - 1) ≫
          I_X.d (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ))) + e_K.f (-((q + 1 : ℕ) : ℤ)) := by
      rw [neg_eq_iff_add_eq_zero]
      simpa [add_assoc] using hcomm.symm
    have happ := congrArg (fun f : K_X.X (-((q + 1 : ℕ) : ℤ)) ⟶ I_X.X (-((q + 1 : ℕ) : ℤ)) =>
      openPullbackInv a (I.X (-((q + 1 : ℕ) : ℤ))) (f.app ⊤ (gen (q + 1) s))) hneg
    rw [app_neg_apply, app_add_apply, map_neg, map_add] at happ
    -- Compute the LHS (dNext term)
    have hlhs : openPullbackInv a (I.X (-((q + 1 : ℕ) : ℤ)))
        (((K_X.d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)) ≫ h.hom (-(q : ℤ)) (-((q + 1 : ℕ) : ℤ))).app ⊤)
          (gen (q + 1) s)) =
        ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) • (affineChartSection a (g (s i)) •
          ((eqToHom (show I.X (-(q : ℤ) - 1) = I.X (-((q + 1 : ℕ) : ℤ)) by
            congr 1; omega)).app (a ''ᵁ ⊤) (H q (fun k => s (i.succAbove k))))) := by
      rw [app_comp_apply]
      have hKd : (K_X.d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ))).app ⊤ (gen (q + 1) s) =
          ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) • ((Scheme.ΓSpecIso A).inv (g (s i)) •
            gen q (fun k => s (i.succAbove k))) := by
        change ((tilde.map ((koszulCochain g).d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)))).val.app (op ⊤))
          (tilde.toOpen _ ⊤ (ω (q + 1) s)) = _
        rw [tilde_map_val_app_toOpen, koszulCochain_d_ιMulti g q s, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsm : ((-1 : A_ring) ^ (i : ℕ) * g (s i)) • ω q (fun k => s (i.succAbove k)) =
            ((-1 : ℤ) ^ (i : ℕ)) • (g (s i) • ω q (fun k => s (i.succAbove k))) := by
          rw [mul_smul]
          cases Nat.even_or_odd (i : ℕ) with
          | inl hev => simp [hev.neg_one_pow]
          | inr hodd => simp [hodd.neg_one_pow]
        rw [hsm, map_zsmul]
        exact congrArg (fun x => ((-1 : ℤ) ^ (i : ℕ)) • x)
          (toOpen_smul_eq ((koszulCochain g).X (-(q : ℤ))) (g (s i)) (ω q (fun k => s (i.succAbove k))))
      rw [hKd, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, Scheme.Modules.Hom.app_smul, map_zsmul, openPullbackInv_smul]
      congr 2
      have hhom_aux : ∀ (j₁ j₂ : ℤ) (hj : j₁ = j₂),
          h.hom (-(q : ℤ)) j₂ =
            h.hom (-(q : ℤ)) j₁ ≫ (Scheme.Modules.pullback a).map (eqToHom (congrArg I.X hj)) := by
        intro j₁ j₂ hj
        subst hj
        rw [eqToHom_refl, (Scheme.Modules.pullback a).map_id]
        exact (Category.comp_id _).symm
      have hhom_eq := hhom_aux (-(q : ℤ) - 1) (-((q + 1 : ℕ) : ℤ)) (by omega)
      rw [hhom_eq, app_comp_apply, openPullbackInv_naturality]
    rw [hlhs] at happ
    refine happ.trans ?_
    congr 1
    · -- prevD term
      rw [app_comp_apply]
      exact openPullbackInv_naturality a (I.d (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ))) _
    · -- e_K term at degree -(q+1)
      by_cases hqn : q + 1 = n
      · subst hqn
        have hsid : s = id := fin_strictMono_eq_id s hs
        subst hsid
        simpa [v] using heK_top
      · simp only [hqn, dite_false]
        have hz : IsZero (((K[Spec A, -(n : ℤ)]).obj (F.obj A')).X (-((q + 1 : ℕ) : ℤ))) :=
          HomologicalComplex.isZero_single_obj_X _ (-(n : ℤ)) _ (-((q + 1 : ℕ) : ℤ)) (by omega)
        have heq0 : e_K.f (-((q + 1 : ℕ) : ℤ)) = 0 := by
          simp only [e_K, HomologicalComplex.comp_f]
          rw [hz.eq_of_src (((K[Spec A, -(n : ℤ)]).map t_inv).f _) 0]
          simp
        rw [heq0, app_zero_apply, map_zero]

end HodgeAtoms
