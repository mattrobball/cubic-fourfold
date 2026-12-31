module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.bounded_space_model
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.atlas_property_of_fppf_prestable_models
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.identified_bounded_model_properties
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.fppf_prestable_isProperHom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.fppf_prestable_native_dimension
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.identified_bounded_model_chart_property
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Smoothness
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Finiteness
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FlatLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FinitePresentationLocalAtSource
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Forget markings and build the native Stacks curve family on the actual bounded
restriction. Flatness and local finite presentation descend on the actual atlas,
then transfer by Stacks 03MJ. Properness supplies quasi-compactness and
quasi-separatedness. The separate geometric inputs are properness descent and the native
fibre-dimension bound. Properness descent and the inherited quasi-compactness bridge remain open; no schematic neighbourhood
or Stacks 0E6F conclusion is assumed here. -/
@[blueprint "fppf_prestable_stacks_curve_family"]
theorem fppf_prestable_stacks_curve_family {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T)
    (F : ∀ i, MarkedCurveFamily (U i) n) (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i))) :
    ∃ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase) (C : Stacks.AlgebraicGeometry.CurveFamily B hZ)
      (eT : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj C.base ≅ T)
      (eX : C.total.obj ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ X)
      (A : Scheme.{u}) (a₀ : yoneda.obj A ⟶ X) (_ : Spaces.EtaleAtlas a₀),
      B.Contains A ∧
      ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (x : C.total.obj.obj (op V)),
        π.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj V)) (eX.hom.app (op V) x) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (C.toBase.hom.app (op V) x) ≫ eT.hom := by
  obtain ⟨B, hZ, T₀, X₀, r, eT, eX, A, a₀, ha₀, hA, hcompat⟩ :=
    bounded_space_model X hX π
  let p : EtalePresentation X := ⟨A, a₀, ha₀⟩
  let rA : A ⟶ T := yoneda.preimage (a₀ ≫ π)
  have hrA : a₀ ≫ π = yoneda.map rA := (yoneda.map_preimage _).symm
  have hflat : Flat rA := atlas_property_of_fppf_prestable_models @Flat
    (fun {S} {m} P {Y} c hc => by have : Etale c := hc; infer_instance)
    f hcover X π F a ha a₀ ha₀ rA hrA
  have hlfp : LocallyOfFinitePresentation rA :=
    atlas_property_of_fppf_prestable_models @LocallyOfFinitePresentation
      (fun {S} {m} P {Y} c hc => by have : Etale c := hc; infer_instance)
      f hcover X π F a ha a₀ ha₀ rA hrA
  have hchart := identified_bounded_model_chart_property B hZ T₀ X₀ r X hX π
    eT eX hcompat p hA
  have hproperTransfer := (identified_bounded_model_properties B hZ T₀ X₀ r
    X hX π eT eX hcompat p hA).2
  have hnflat : Stacks.AlgebraicGeometry.Space.IsFlat B Stacks.AlgebraicGeometry.integerBase hZ r.hom :=
    hchart @Flat Stacks.AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget hflat
  have hnlfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B Stacks.AlgebraicGeometry.integerBase hZ r.hom :=
    hchart @LocallyOfFinitePresentation
      Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hlfp
  have hnproper : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase hZ r.hom :=
    hproperTransfer (fppf_prestable_isProperHom f hcover X hX π F a ha)
  let C : Stacks.AlgebraicGeometry.CurveFamily B hZ :=
    { base := T₀
      total := X₀
      toBase := r
      flat := hnflat
      proper := hnproper
      finitePresentation := ⟨hnlfp, hnproper.2.1.2,
        Stacks.AlgebraicGeometry.Space.isQuasiSeparated_of_isSeparated B Stacks.AlgebraicGeometry.integerBase hZ hnproper.1⟩
      relativeDimensionLE := fppf_prestable_native_dimension f hcover X hX π F a ha
        B hZ T₀ X₀ r eT eX hcompat A a₀ ha₀ hA }
  exact ⟨B, hZ, C, eT, eX, A, a₀, ha₀, hA, hcompat⟩

end HodgeAtoms.Stack
