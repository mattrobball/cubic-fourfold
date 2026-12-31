module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison derivedStructureSheaf
  derivedPushforwardCompIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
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

/-- Factor the projective Koszul frame through the ordinary rank-one module. -/
theorem nodalKoszulFrame_factor {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    [IsOpenImmersion a] (j : V[A, r] ⟶ f.smoothLocus.toScheme) [IsOpenImmersion j]
    (sq : IsPullback (j ≫ f.smoothLocus.ι) quot[A, r] i a)
    (eE : (pullback (j ≫ f.smoothLocus.ι)).obj
      ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent) :
  let n := c + 1
  let S := Spec (CommRingCat.of R)
  let P := Proj (homogeneousSubmodule R M)
  let p := projToSpec R M
  let L := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
  let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
  let Ω := relativeDifferentialSheaf p
  let eΩ : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T :=
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
  let k := j ≫ f.smoothLocus.ι
  let q := quot[A, r]
  let B := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let Y := Spec (CommRingCat.of B)
  let chart : LCICurveChart f :=
    { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := n
      positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr
      comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
  let D := (SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω)
  letI : D.IsQuasicoherent := hD
  let χ := (pullbackExteriorPowerComparison i n).app Ω
  let hχ : IsIso χ := inferInstance
  let αC := ((pullbackId C).app L).symm ≪≫
    schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart
  let eD : (pullback k).obj D ≅ 𝟙_ Y.Modules :=
    (pullback k).mapIso ((@asIso _ _ _ _ χ hχ).symm ≪≫ (pullback i).mapIso eΩ) ≪≫
      (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
      ((pullbackComp q a).app T).symm ≪≫
      (pullback q).mapIso (t ≪≫ tildeSelf) ≪≫ pullbackObjUnitIso q
  let eLine := affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank
    k (𝟙_ Y.Modules) (𝟙_ Y.Modules) eD eE
  let ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B B) := (pullback k).mapIso αC ≪≫ eLine ≪≫
    MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
    MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm
  nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE t hD = ℓ ≪≫ tildeSelfULift B := by
  dsimp only
  rw [tildeSelfULift_eq]
  rfl

end HodgeAtoms
