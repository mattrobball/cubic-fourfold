module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.AlgebraExtension.BaseRestriction
public import StacksFrontier.Deformation.AlgebraExtension.InducedKernelMap

open CategoryTheory
open Stacks.Deformation (AlgebraExtension)

namespace HodgeAtoms.Stack

universe w

/-- Every square-zero algebra extension has a universal self-extension over its reduction:
rewriting its base algebra structure by the identity, it is the universal extension of
algebras over the reduction by the same module, and restricted along its original
structure map it is the original extension. -/
public theorem affineObstruction_self_extension
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J CommRingCat.{w}]
    {A O : Sheaf J CommRingCat.{w}} {a : A ⟶ O}
    {M : SheafOfModules.{w} ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj O)}
    (P : AlgebraExtension a M) :
    ∃ E : AlgebraExtension P.reduction M,
      (∀ (N : SheafOfModules.{w}
          ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj O))
        (F : AlgebraExtension P.reduction N),
          ∃! f : M ⟶ N, Nonempty (AlgebraExtension.MapAlong f E F)) ∧
      Nonempty (AlgebraExtension.MapAlong (𝟙 M)
        (E.restrictAlong P.algebraMap)
        (P.algebraMap_reduction.symm ▸ P :
          AlgebraExtension (P.algebraMap ≫ P.reduction) M)) := by
  let mk : ∀ {a0 : A ⟶ O} (Q : AlgebraExtension a0 M),
      AlgebraExtension Q.reduction M := fun Q =>
    { extension := Q.extension
      reduction := Q.reduction
      locallySurjective := Q.locallySurjective
      squareZero := Q.squareZero
      algebraMap := 𝟙 Q.extension
      algebraMap_reduction := Category.id_comp Q.reduction
      kernelInclusion := Q.kernelInclusion
      kernelZero := Q.kernelZero
      kernelUniversal := Q.kernelUniversal }
  let E : AlgebraExtension P.reduction M := mk P
  refine ⟨E, ?_, ?_⟩
  · intro N F
    let f0 : M ⟶ N :=
      AlgebraExtension.inducedKernelMap E F F.algebraMap F.algebraMap_reduction
    refine ⟨f0, ?_, ?_⟩
    · refine ⟨AlgebraExtension.mapAlongInducedKernelMap E F F.algebraMap
        F.algebraMap_reduction ?_⟩
      dsimp only [E, mk]
      exact Category.id_comp F.algebraMap
    · intro f hf
      obtain ⟨g⟩ := hf
      rcases g with ⟨gHom, gRed, gAlg, gKer⟩
      have hhom : gHom = F.algebraMap := by
        dsimp only [E, mk] at gAlg
        exact gAlg
      cases hhom
      have hf_eq : f = AlgebraExtension.inducedKernelMap E F F.algebraMap gRed :=
        AlgebraExtension.MapAlong.eq_inducedKernelMap
          (P := E) (Q := F) (φ := f)
          { hom := F.algebraMap
            reduction_comm := gRed
            algebraMap_comm := gAlg
            kernel_comm := gKer }
      rw [hf_eq]
  · let h : a = P.algebraMap ≫ P.reduction := P.algebraMap_reduction.symm
    let Q' : AlgebraExtension (P.algebraMap ≫ P.reduction) M := h ▸ P
    have cast_ext : ∀ {a0 b : A ⟶ O} (e : a0 = b) (Q : AlgebraExtension a0 M),
        (e ▸ Q).extension = Q.extension := by
      intro a0 b e Q
      cases e
      rfl
    have cast_heq : ∀ {a0 b : A ⟶ O} (e : a0 = b) (Q : AlgebraExtension a0 M),
        HEq (e ▸ Q).reduction Q.reduction ∧
        HEq (e ▸ Q).algebraMap Q.algebraMap ∧
        ∀ {U : Cᵒᵖ} (m : M.val.obj U), HEq ((e ▸ Q).incl m) (Q.incl m) := by
      intro a0 b e Q
      cases e
      exact ⟨HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩
    have eqToHom_app_heq : ∀ {F G : Sheaf J CommRingCat.{w}} (e : F = G)
        (U : Cᵒᵖ) (x : F.obj.obj U), HEq ((eqToHom e).hom.app U x) x := by
      intro F G e U x
      cases e
      rfl
    have eExt : Q'.extension = P.extension := cast_ext h P
    have hprops := cast_heq h P
    have hred : HEq Q'.reduction P.reduction := hprops.1
    have halg : HEq Q'.algebraMap P.algebraMap := hprops.2.1
    have hincl : ∀ {U : Cᵒᵖ} (m : M.val.obj U), HEq (Q'.incl m) (P.incl m) := hprops.2.2
    let hom : P.extension ⟶ Q'.extension := eqToHom eExt.symm
    refine ⟨?_⟩
    refine
      { hom := hom
        reduction_comm := ?_
        algebraMap_comm := ?_
        kernel_comm := ?_ }
    · have hh : P.reduction = hom ≫ Q'.reduction := by
        have h' := (conj_eqToHom_iff_heq P.reduction Q'.reduction eExt.symm rfl).2 hred.symm
        simpa [hom] using h'
      exact hh.symm
    · have ha : Q'.algebraMap = P.algebraMap ≫ hom := by
        have h' := (conj_eqToHom_iff_heq' Q'.algebraMap P.algebraMap rfl eExt.symm).2 halg
        simpa [hom] using h'
      rw [ha]
      have hE : E.algebraMap = 𝟙 P.extension := rfl
      change P.algebraMap ≫ E.algebraMap ≫ hom = P.algebraMap ≫ hom
      rw [hE, Category.id_comp]
    · intro U m
      have h1 : HEq (hom.hom.app U (P.incl m)) (P.incl m) := by
        simpa [hom, mk, Stacks.Deformation.AlgebraExtension.restrictAlong] using
          eqToHom_app_heq eExt.symm U (P.incl m)
      have h2 : HEq (Q'.incl m) (P.incl m) := hincl m
      exact eq_of_heq (h1.trans h2.symm)

end HodgeAtoms.Stack
