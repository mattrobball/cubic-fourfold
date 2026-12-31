module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic

/-!
# Holomorphic sections of a complex vector bundle

The sections, restrictions, addition and sheaf condition are those of the library's sheaf of
holomorphic sections `TauCeti.holomorphicSectionSheaf`. The only part added here is the
pointwise action of the existing holomorphic-function sheaf `TauCeti.holomorphicStructureSheaf`,
which makes it a sheaf of `O_M`-modules.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped ContDiff Manifold Bundle


namespace HodgeAtoms

/-- The holomorphic section sheaf of the bundle presented by `Z`: the library's sheaf
`TauCeti.holomorphicSectionSheaf` of holomorphic sections, with the pointwise action of the
existing `O_M`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf"]
noncomputable def holomorphicSectionSheaf
    (d : ℕ) (M : Type) [TopologicalSpace M]
  [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
  [T2Space M] [SecondCountableTopology M]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (ι : Type) (Z : VectorBundleCore ℂ M F ι)
  [ContMDiffVectorBundle ω F Z.Fiber 𝓘(ℂ, Fin d → ℂ)] :
    SheafOfModules ((sheafCompose (Opens.grothendieckTopology M)
      (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M)) := by
  let L := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) F Z.Fiber
  let R := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M
  let incl (U : Opens M) : ContMDiffMap 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) U M ω :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  letI (U : Opens M) : ContMDiffVectorBundle ω F (⇑(incl U) *ᵖ Z.Fiber)
      𝓘(ℂ, Fin d → ℂ) := ContMDiffVectorBundle.pullback F Z.Fiber _ (incl U)
  letI (U : Opens M) (x : U) : AddCommGroup ((⇑(incl U) *ᵖ Z.Fiber) x) :=
    inferInstanceAs (AddCommGroup (Z.Fiber x.val))
  -- analyticity into the total space of `Z` over `U` is analyticity into the pullback to `U`
  have hpred (U : Opens M) (s : (x : U) → (⇑(incl U) *ᵖ Z.Fiber) x) :
      ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F)) ω
          (fun x : U => TotalSpace.mk' F x (s x)) ↔
        ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F)) ω
          (fun x : U => TotalSpace.mk' F (E := Z.Fiber) (x : M) (s x)) := by
    refine forall_congr' fun x => ?_
    rw [contMDiffAt_section_iff, contMDiffAt_totalSpace_iff]
    exact (and_iff_right (contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω) x)).symm
  letI (U : Opens M) (x : U) : Module (R.obj.obj (op U)) (Z.Fiber x) :=
    Module.compHom _
      ({ toFun := fun f => f x
         map_one' := TauCeti.holomorphicStructureSheaf.one_apply x
         map_mul' := fun f g => TauCeti.holomorphicStructureSheaf.mul_apply f g x
         map_zero' := TauCeti.holomorphicStructureSheaf.zero_apply x
         map_add' := fun f g => TauCeti.holomorphicStructureSheaf.add_apply f g x } :
        R.obj.obj (op U) →+* ℂ)
  letI (U : Opens M) : SMul (R.obj.obj (op U)) (L.obj.obj (op U)) :=
    ⟨fun f s => TauCeti.holomorphicSectionSheaf.ofContMDiff (fun x => f x • s x)
      ((hpred U _).mp ((TauCeti.holomorphicStructureSheaf.contMDiff f).smul_section
        ((hpred U (TauCeti.holomorphicSectionSheaf.toFun _ _ _ s)).mpr
          (TauCeti.holomorphicSectionSheaf.contMDiff s))))⟩
  letI (U : Opens M) : Module (R.obj.obj (op U)) (L.obj.obj (op U)) :=
    Function.Injective.module _
      ({ toFun := fun s => TauCeti.holomorphicSectionSheaf.toFun _ _ _ s
         map_zero' := funext fun x => TauCeti.holomorphicSectionSheaf.zero_apply x
         map_add' := fun s t => funext fun x =>
           TauCeti.holomorphicSectionSheaf.add_apply s t x } : L.obj.obj (op U) →+ ((x : U) → Z.Fiber x))
      (fun _ _ h => TauCeti.holomorphicSectionSheaf.ext (congrFun h))
      (fun _ _ => funext fun x => TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x)
  have hsmul (U : Opens M) (f : R.obj.obj (op U)) (s : L.obj.obj (op U)) (x : U) :
      TauCeti.holomorphicSectionSheaf.toFun _ _ _ (f • s) x =
        f x • TauCeti.holomorphicSectionSheaf.toFun _ _ _ s x :=
    TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x
  let P : PresheafOfModules (R.obj ⋙ forget₂ _ _) :=
    { obj := fun U => ModuleCat.of (R.obj.obj U) (L.obj.obj (op (unop U)))
      map := fun {U V} h => ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars ((R.obj ⋙ forget₂ CommRingCat RingCat).map h).hom).obj
          (ModuleCat.of (R.obj.obj V) (L.obj.obj (op (unop V)))))
        { toFun := fun s => L.obj.map h s
          map_add' := fun _ _ => (L.obj.map h).hom.map_add _ _
          map_smul' := fun r s => by
            refine TauCeti.holomorphicSectionSheaf.ext fun x => ?_
            refine (TauCeti.holomorphicSectionSheaf.map_apply h _ x).trans ?_
            refine (hsmul (unop U) r s _).trans ?_
            refine Eq.trans ?_ (hsmul (unop V) (R.obj.map h r) (L.obj.map h s) x).symm
            refine congrArg₂ (· • ·) (TauCeti.holomorphicStructureSheaf.map_apply h r x).symm
              (TauCeti.holomorphicSectionSheaf.map_apply h s x).symm }
      map_id := fun _ => by ext s; rfl
      map_comp := fun {U V W} f g => by
        ext s
        exact ConcreteCategory.congr_hom (L.obj.map_comp f g) s }
  refine ⟨P, ?_⟩
  let e : (P.presheaf ⋙ forget Ab) ≅ (L.obj ⋙ forget (ModuleCat ℂ)) :=
    NatIso.ofComponents (fun U => Iso.refl _) (by intro U V h; rfl)
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)]
  exact (Presheaf.isSheaf_of_iso_iff e).mpr
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat ℂ))).mp L.property)

end HodgeAtoms
