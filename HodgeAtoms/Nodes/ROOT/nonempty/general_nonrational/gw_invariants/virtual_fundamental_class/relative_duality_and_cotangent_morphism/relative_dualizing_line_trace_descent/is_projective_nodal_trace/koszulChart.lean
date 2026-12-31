module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp
  derivedStructureSheaf pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- The affine Koszul condition of `IsProjectiveNodalTrace` for one map `κ` and one chart: on an
affine open of projective space where the curve is cut out by the sequence `r`, with a frame of the
conormal determinant and a frame of the twisting sheaf, `κ` is the normalized Koszul evaluation. -/
noncomputable def IsNodalKoszulChart
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (κ : R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))) ⟶
      (D[Proj (homogeneousSubmodule R M), -((c + 1 : ℕ) : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)) : Prop := by
  let n := c + 1
  let S := Spec (CommRingCat.of R)
  let P := Proj (homogeneousSubmodule R M)
  let p := projToSpec R M
  let L := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
  let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  let eΩ : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T :=
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
  let ω := (D[C, -1]).obj L
  let d : (D[P, -(n : ℤ)]).obj T ≅ (D[P, -1 - c]).obj T :=
    eqToIso (congrArg (fun j : ℤ => (D[P, j]).obj T) (by dsimp [n]; omega))
  let ideal {A : Type u} [CommRing A] (r : Fin c → A) :=
    Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let quotient {A : Type u} [CommRing A] (r : Fin c → A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ideal r)))
  let chart : LCICurveChart f :=
    { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := n
      positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr
      comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
  let D := (SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω)
  let E := (SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj
  exact ∃ (hΩ : Ω.IsQuasicoherent) (hD : D.IsQuasicoherent), by
    letI : Ω.IsQuasicoherent := hΩ
    letI : D.IsQuasicoherent := hD
    let χ := (pullbackExteriorPowerComparison i n).app Ω
    let hχ : IsIso χ := inferInstance
    let αC := ((pullbackId C).app L).symm ≪≫
      schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart
    let B := A ⧸ ideal r
    let Y := Spec (CommRingCat.of B)
    let q := quotient r
    let eD : (pullback k).obj D ≅ 𝟙_ Y.Modules :=
      (pullback k).mapIso ((@asIso _ _ _ _ χ hχ).symm ≪≫ (pullback i).mapIso eΩ) ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
        ((pullbackComp q a).app T).symm ≪≫
        (pullback q).mapIso (t ≪≫ tildeSelf) ≪≫ pullbackObjUnitIso q
    let eLine := affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank
      k (𝟙_ Y.Modules) (𝟙_ Y.Modules) eD eE
    let ℓ := (pullback k).mapIso αC ≪≫ eLine ≪≫
      MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
      MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (ULift.moduleEquiv.toModuleIso :
          ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm
    exact IsSchemeAffineKoszulTrace i L T (κ ≫ d.hom) r a k sq ℓ t

/-- The frame of the nodal dualizing line on a chart that `IsNodalKoszulChart` uses: the ordered
conormal frame `eE` and the frame `t` of the twisting sheaf, through the local determinant line. -/
noncomputable def nodalKoszulFrame
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent) :
    (pullback k).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)) ≅
      tilde (R := CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
        (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
          (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) := by
  let n := c + 1
  let S := Spec (CommRingCat.of R)
  let P := Proj (homogeneousSubmodule R M)
  let p := projToSpec R M
  let L := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
  let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  let eΩ : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T :=
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
  let ideal {A : Type u} [CommRing A] (r : Fin c → A) :=
    Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let quotient {A : Type u} [CommRing A] (r : Fin c → A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ideal r)))
  let chart : LCICurveChart f :=
    { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := n
      positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr
      comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
  let D := (SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω)
  let E := (SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj
  letI : D.IsQuasicoherent := hD
  let χ := (pullbackExteriorPowerComparison i n).app Ω
  let hχ : IsIso χ := inferInstance
  let αC := ((pullbackId C).app L).symm ≪≫
    schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart
  let B := A ⧸ ideal r
  let Y := Spec (CommRingCat.of B)
  let q := quotient r
  let eD : (pullback k).obj D ≅ 𝟙_ Y.Modules :=
    (pullback k).mapIso ((@asIso _ _ _ _ χ hχ).symm ≪≫ (pullback i).mapIso eΩ) ≪≫
      (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
      ((pullbackComp q a).app T).symm ≪≫
      (pullback q).mapIso (t ≪≫ tildeSelf) ≪≫ pullbackObjUnitIso q
  let eLine := affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank
    k (𝟙_ Y.Modules) (𝟙_ Y.Modules) eD eE
  exact (pullback k).mapIso αC ≪≫ eLine ≪≫
    MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
    MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (ULift.moduleEquiv.toModuleIso :
        ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm

/-- The Koszul condition on a chart is the affine trace condition for the frame
`nodalKoszulFrame`. -/
theorem isNodalKoszulChart_iff
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (κ : R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))) ⟶
      (D[Proj (homogeneousSubmodule R M), -((c + 1 : ℕ) : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)) :
    IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sq eE t ↔
      ∃ (_ : (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules).IsQuasicoherent) (hD : _), IsSchemeAffineKoszulTrace i
        (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))
        (κ ≫ (eqToIso (congrArg (fun j : ℤ => (D[Proj (homogeneousSubmodule R M), j]).obj
          (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
            (show -((c + 1 : ℕ) : ℤ) = -1 - c by omega))).hom) r a k sq
        (nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE t hD) t := by
  exact Iff.rfl

end HodgeAtoms
