module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.geometry_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalLine
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.conormal_sheaf.kernel_unit_form
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- For a smooth connected projective complex scheme `X` over `Spec ℂ` and a smooth connected
closed center `Z` of codimension `r ≥ 2` represented by Hironaka ideal data `I`, let
`X̃ = I.blowUp`, let `D` be its actual exceptional closed subscheme
`I.exceptionalDivisor.subscheme`, let `j : D ↪ X̃` be the inclusion induced by
`I.comapIso I.blowUpπ`, and let `πD : D ⟶ Z` be the projection induced by the same
isomorphism. Let `C` be the native conormal sheaf
`(Scheme.Hom.conormal I.subschemeι).obj` and let `N_{Z/X} = SheafOfModules.dual C` be the
normal sheaf. Hironaka's projective bundle `P(F)` is `Proj_Z(Sym F)`, whereas Iritani's
`P(N_{Z/X})` is Grothendieck notation for `Proj_Z(Sym(N_{Z/X}^∨))`; since
`C = N_{Z/X}^∨`, the exceptional divisor is identified over `Z`, by `e`, with Hironaka's
`P(C)`, not with Hironaka's `P(N_{Z/X})`. Let `DD = SheafOfModules.dual N_{Z/X}`, so
`DD = N_{Z/X}^∨` and bidual evaluation gives `C ≅ DD`. The argument to the
tautological-line provider is the dual of `N_{Z/X}`, not `N_{Z/X}` itself: with `E_N` the
finite locally free sheaf `⟨N_{Z/X}, hN⟩`, put
`Ndual = HodgeAtoms.Stack.dualQuasicoherent E_N`, whose underlying module is `DD`, and let
`q = HodgeAtoms.Stack.schemeTautologicalLine Ndual`, i.e. `O(-1)` on
`P(DD) = Proj_Z(Sym DD)`, the dual of `HodgeAtoms.Stack.schemeTautologicalO1 Ndual`. Let
`φ : P(C) ≅ P(DD)` over `Z` be the isomorphism induced on affine charts by the inverse
bidual sections. Then, with the Cartier, conormal-kernel, projective-bundle and
ideal-quotient data assembled from `ordinary_exceptional_geometry_data`, the pullback along
`j` of the dual of the actual invertible exceptional ideal `I.comap I.blowUpπ` (the native
`O_{X̃}(D)`) is canonically isomorphic, as a TauCeti invertible sheaf on `D`, to the pullback
of `q` along the composite `e.hom ≫ φ.hom : D ⟶ P(DD)`; the corresponding `O(1)` isomorphism
`α` and the pullback–dual compatibility equations for `α` and its dual `β` are those stated
in the conclusion. This is the exceptional-normal-line identification needed to convert the
divisor class to the relative hyperplane class; it makes no assertion about `N₁(X)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data"]
theorem HodgeAtoms.ordinary_exceptional_hyperplane_required_data
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let Eideal := I.comap I.blowUpπ
    let j : I.exceptionalDivisor.subscheme ⟶ I.blowUp :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι
    let πD : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
    let C : Scheme.Modules _ := (Scheme.Hom.conormal I.subschemeι).obj
    let idealIncl : I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    ∃ hCart : Eideal.IsEffectiveCartier,
      let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hCart.toInvertibleSheaf
      j = I.exceptionalDivisor.subschemeι ∧
      I.exceptionalDivisor = Eideal ∧
      ∃ hIqc : I.toModules.IsQuasicoherent,
        letI := hIqc
        ∃ hC : C.IsQuasicoherent,
          letI := hC
          ∃ eK : kernel ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
              (SheafOfModules.unit X.ringCatSheaf)) ≅ I.toModules,
            eK.hom ≫ idealIncl =
              kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
                (SheafOfModules.unit X.ringCatSheaf)) ∧
            let ψ : (Scheme.Modules.pullback I.subschemeι).obj I.toModules ≅ C :=
              ((Scheme.Modules.pullback I.subschemeι).mapIso eK).symm ≪≫
                (HodgeAtoms.conormalSheafKernelUnitIso I.subschemeι).symm
            ∃ e : I.exceptionalDivisor.subscheme ≅ C.projectiveBundle,
              e.hom ≫ C.projectiveBundleπ = πD ∧
              e.hom ≫
                @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules C hIqc hC
                  ψ.hom (IsIso.epi_of_iso ψ.hom) =
                j ≫ I.blowUpToProjectiveBundle ∧
              ∃ _hCflf : Scheme.Modules.isFiniteLocallyFree I.subscheme C,
                ∃ eBidual : C ≅ SheafOfModules.dual
                    (SheafOfModules.dual C),
                  eBidual.hom = TauCeti.doubleDualMap C ∧
                  (let N : Scheme.Modules _ := SheafOfModules.dual C
                   ∃ hN : Scheme.Modules.isFiniteLocallyFree I.subscheme N,
                     ∃ hrank : ∀ x : I.subscheme, ∃ U : I.subscheme.Opens, x ∈ U ∧
                       Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅
                         SheafOfModules.free (Fin r)),
                       let E_N : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf I.subscheme :=
                         ⟨N, hN⟩
                       let DD : Scheme.Modules _ := SheafOfModules.dual N
                       let Ndual := HodgeAtoms.Stack.dualQuasicoherent E_N
                       let O1 := HodgeAtoms.Stack.schemeTautologicalO1 Ndual
                       let q := HodgeAtoms.Stack.schemeTautologicalLine Ndual
                       ∃ hDD : DD.IsQuasicoherent,
                         letI := hDD
                         ∃ φ : C.projectiveBundle ≅ DD.projectiveBundle,
                           φ.hom ≫ DD.projectiveBundleπ = C.projectiveBundleπ ∧
                           (e.hom ≫ φ.hom) ≫ DD.projectiveBundleπ = πD ∧
                           (∀ U : I.subscheme.affineOpens,
                             let fU : Γ(DD, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(C, U.1) :=
                               (eBidual.inv.val.app (Opposite.op U.1)).hom
                             ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range fU) = ⊤,
                               colimit.ι (projectiveBundleGluingData C).functor U ≫ φ.hom =
                                 affineProjectiveBundle.map
                                   (RingHom.id Γ(I.subscheme, U)) fU hq ≫
                                   colimit.ι (projectiveBundleGluingData DD).functor U) ∧
                           ∃ qI : (Scheme.Modules.pullback I.blowUpπ).obj I.toModules ⟶
                               Eideal.sheaf,
                             qI ≫ Eideal.sheafι =
                               (Scheme.Modules.pullback I.blowUpπ).map idealIncl ≫
                                 (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom ∧
                             ∃ α : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
                                   hCart.toInvertibleSheaf ≅
                                 (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                   (e.hom ≫ φ.hom)).obj O1,
                               (∃ (hsq : j ≫ I.blowUpπ = πD ≫ I.subschemeι)
                                  (hπ : (e.hom ≫ φ.hom) ≫ DD.projectiveBundleπ = πD),
                                 (Scheme.Modules.pullback πD).map ψ.inv ≫
                                   (Scheme.Modules.pullbackComp πD I.subschemeι).hom.app I.toModules ≫
                                   (Scheme.Modules.pullbackCongr hsq.symm).hom.app I.toModules ≫
                                   (Scheme.Modules.pullbackComp j I.blowUpπ).inv.app I.toModules ≫
                                   (Scheme.Modules.pullback j).map qI ≫
                                   eqToHom
                                     ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
                                       j hCart.toInvertibleSheaf).trans
                                       (congrArg (Scheme.Modules.pullback j).obj
                                         hCart.toInvertibleSheaf_obj)).symm ≫
                                   α.hom.hom ≫
                                   eqToHom
                                     (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
                                       (e.hom ≫ φ.hom) O1) =
                                 (Scheme.Modules.pullback πD).map eBidual.hom ≫
                                   (Scheme.Modules.pullbackCongr hπ.symm).hom.app DD ≫
                                   (Scheme.Modules.pullbackComp (e.hom ≫ φ.hom)
                                     DD.projectiveBundleπ).inv.app DD ≫
                                   (Scheme.Modules.pullback (e.hom ≫ φ.hom)).map
                                     (HodgeAtoms.Stack.schemeDegreeOneQuotient E_N)) ∧
                               ∃ β : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj OD ≅
                                   (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                     (e.hom ≫ φ.hom)).obj q,
                                 let toFLF (S : Scheme.{0}) :=
                                   TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree S
                                 let flfPull {S T : Scheme.{0}} (f : S ⟶ T) :=
                                   TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f
                                 let hPullOD : (toFLF _).obj
                                     ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj OD) =
                                     (flfPull j).obj ((toFLF _).obj OD) := by
                                   apply ObjectProperty.FullSubcategory.ext
                                   exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                                     j ((toFLF _).obj OD)).symm
                                 let hPullQ : (toFLF _).obj
                                     ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                       (e.hom ≫ φ.hom)).obj q) =
                                     (flfPull (e.hom ≫ φ.hom)).obj ((toFLF _).obj q) := by
                                   apply ObjectProperty.FullSubcategory.ext
                                   exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                                     (e.hom ≫ φ.hom) ((toFLF _).obj q)).symm
                                 let hDualCart : (toFLF _).obj OD =
                                     ((toFLF _).obj hCart.toInvertibleSheaf).dual := by
                                   apply ObjectProperty.FullSubcategory.ext
                                   exact TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj
                                     hCart.toInvertibleSheaf
                                 let hDualO1 : (toFLF _).obj q = ((toFLF _).obj O1).dual := by
                                   apply ObjectProperty.FullSubcategory.ext
                                   exact TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj O1
                                 let hPullPosJ : (flfPull j).obj
                                     ((toFLF _).obj hCart.toInvertibleSheaf) =
                                     (toFLF _).obj
                                       ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
                                         hCart.toInvertibleSheaf) := by
                                   apply ObjectProperty.FullSubcategory.ext
                                   exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                                     j ((toFLF _).obj hCart.toInvertibleSheaf)
                                 let hPullPosO1 : (flfPull (e.hom ≫ φ.hom)).obj ((toFLF _).obj O1) =
                                     (toFLF _).obj
                                       ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                                         (e.hom ≫ φ.hom)).obj O1) := by
                                   apply ObjectProperty.FullSubcategory.ext
                                   exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                                     (e.hom ≫ φ.hom) ((toFLF _).obj O1)
                                 (toFLF _).map β.hom ≫
                                   eqToHom hPullQ ≫
                                   (flfPull (e.hom ≫ φ.hom)).map (eqToHom hDualO1) ≫
                                   (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
                                     (e.hom ≫ φ.hom) ((toFLF _).obj O1)).hom =
                                 eqToHom hPullOD ≫
                                   (flfPull j).map (eqToHom hDualCart) ≫
                                   (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
                                     j ((toFLF _).obj hCart.toInvertibleSheaf)).hom ≫
                                   TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualFunctor.map
                                     (eqToHom hPullPosO1 ≫
                                       (toFLF _).map α.inv ≫
                                       eqToHom hPullPosJ.symm).op) := by
  obtain ⟨hCart, hj, hExc, hIqc, hrest⟩ :=
    HodgeAtoms.ordinary_exceptional_geometry_data I fX fZ hcompat r hr hcodim
  letI := hIqc
  obtain ⟨hC, hrest⟩ := hrest
  letI := hC
  obtain ⟨eK, hK, e, heπ, hemap, hCflf, eBidual, hbid, hN, hrank, hDD, hrest⟩ := hrest
  letI := hDD
  obtain ⟨φ, hφ, hφπ, hφaff, qI, hqI⟩ := hrest
  let E_N : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf I.subscheme := ⟨_, hN⟩
  have hframes (x : I.subscheme) : ∃ U : I.subscheme.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E_N.obj ≅
        SheafOfModules.free (Fin r)) := by
    classical
    obtain ⟨U, hx, σ, _, _⟩ := E_N.exists_generatingSections x
    let := Fintype.ofFinite σ.I
    have hcard : Fintype.card σ.I = r := by
      rw [← Nat.card_eq_fintype_card, ← E_N.rank_apply_eq_natCard hx σ]
      exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E_N r).mp
        hrank x
    let indexIso := (Fintype.equivFinOfCardEq hcard).toIso
    have freeIso : SheafOfModules.free (R := U.toScheme.ringCatSheaf) σ.I ≅
        SheafOfModules.free (Fin r) := by
      simpa only [SheafOfModules.freeFunctor_obj] using
        (SheafOfModules.freeFunctor (R := U.toScheme.ringCatSheaf)).mapIso indexIso
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictIsoFreeOfOverIsoFree E_N.obj U
      (asIso σ.π).symm) ≪≫ freeIso⟩⟩
  rw [← hj] at hemap
  refine ⟨hCart, hj, hExc, hIqc, hC, eK, hK, e, heπ, hemap, hCflf,
    eBidual, hbid, hN, hframes, hDD, φ, hφ, hφπ, hφaff, qI, hqI, ?_⟩
  exact HodgeAtoms.ordinary_exceptional_line_comparison I
    hCart hj hExc hIqc hC eK hK e heπ hemap hCflf eBidual hbid hN hDD
    φ hφ hφπ hφaff qI hqI

end
