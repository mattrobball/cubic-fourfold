module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_acyclic_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.pullback_sections_bijective
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.pullback_sections_closed
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.PushforwardAffine
import StacksFrontier.AlgebraicGeometry.Spaces.BeauvilleLaszloGlueingProperties

/-! # Lifting sections of a line bundle on genus-zero curves -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Global sections of a line bundle of nonnegative component degrees on a genus-zero prestable
curve over an affine base lift along every surjection of base rings. -/
theorem surjective_pullbackSectionsLE_of_genusZero
    {B' B : CommRingCat.{0}} (φ : B' ⟶ B) (hφ : Function.Surjective φ)
    {X X' : Scheme.{0}} {f : X ⟶ Spec B} {f' : X' ⟶ Spec B'} {p : X ⟶ X'} [PrestableFamily f']
    (hgen : GenusZero f') (hsq : IsPullback p f f' (Spec.map φ)) (L' : InvertibleSheaf X')
    (hnonneg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec B'),
      ∀ (v : Set ↥(pullback f' s)) (hv : v ∈ irreducibleComponents ↥(pullback f' s)),
        let g := (pullback f' s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd f' s⟩
        0 ≤ InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback
            (pullback.fst f' s)).obj L'))) :
    Function.Surjective (p.pullbackSectionsLE L'.obj ⊤ ⊤ p.preimage_top.ge) := by
  obtain ⟨hfin, hbc⟩ := genusZero_acyclic_pushforward f' hgen L' hnonneg
  haveI : IsIso ((Scheme.Modules.pushforwardBaseChange
      (CommSq.mk (pullback.condition (f := f') (g := Spec.map φ)))).app L'.obj) :=
    hbc (Spec.map φ)
  have hMqc : ((Scheme.Modules.pushforward f').obj L'.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hfin
  have hφ' : Function.Surjective φ.hom := by
    intro b
    obtain ⟨a, ha⟩ := hφ b
    exact ⟨a, ha⟩
  haveI : IsClosedImmersion (Spec.map φ) :=
    (Stacks.BeauvilleLaszlo.isClosedImmersion_SpecMap_iff φ).mpr hφ'
  haveI : ((Scheme.Modules.pushforward f').obj L'.obj).IsQuasicoherent := hMqc
  haveI : (((Scheme.Modules.pullback (Spec.map φ)).obj
      ((Scheme.Modules.pushforward f').obj L'.obj)).IsQuasicoherent) :=
    Stacks.Modules.isQuasicoherent_pullback _ _ hMqc
  haveI : (((Scheme.Modules.pushforward (Spec.map φ)).obj
      ((Scheme.Modules.pullback (Spec.map φ)).obj
        ((Scheme.Modules.pushforward f').obj L'.obj))).IsQuasicoherent) :=
    Stacks.Modules.isQuasicoherent_pushforward_of_isAffineHom _ _ (by infer_instance)
  have hsurj_gLE : Function.Surjective
      ⇑((Spec.map φ).pullbackSectionsLE ((Scheme.Modules.pushforward f').obj L'.obj) ⊤ ⊤
        (Spec.map φ).preimage_top.ge) :=
    surjective_pullbackSectionsLE_top_of_isClosedImmersion (Spec.map φ)
      ((Scheme.Modules.pushforward f').obj L'.obj)
  have h3 := fun s => Scheme.Modules.pushforwardBaseChange_app_app_pullbackSectionsLE
    (CommSq.mk (pullback.condition (f := f') (g := Spec.map φ))) L'.obj ⊤ ⊤
    (Spec.map φ).preimage_top.ge s
  simp only [Scheme.Hom.preimage_top] at h3
  have hb : Function.Bijective
      ⇑(((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := f') (g := Spec.map φ)))).app L'.obj).app ⊤) :=
    ConcreteCategory.bijective_of_isIso _
  have hsurj_p₀ : Function.Surjective
      ⇑((pullback.fst f' (Spec.map φ)).pullbackSectionsLE L'.obj ⊤ ⊤
        (pullback.fst f' (Spec.map φ)).preimage_top.ge) := by
    intro t
    obtain ⟨u, hu⟩ := hb.surjective t
    obtain ⟨s, hs⟩ := hsurj_gLE u
    refine ⟨s, ?_⟩
    have hs2 : (pullback.fst f' (Spec.map φ)).pullbackSectionsLE L'.obj ⊤ ⊤
        (pullback.fst f' (Spec.map φ)).preimage_top.ge s =
        ((Scheme.Modules.pushforwardBaseChange
          (CommSq.mk (pullback.condition (f := f') (g := Spec.map φ)))).app L'.obj).app ⊤
          ((Spec.map φ).pullbackSectionsLE ((Scheme.Modules.pushforward f').obj L'.obj) ⊤ ⊤
            (Spec.map φ).preimage_top.ge s) := (h3 s).symm
    rw [hs2, hs, hu]
  have he_p : hsq.isoPullback.hom ≫ pullback.fst f' (Spec.map φ) = p :=
    hsq.isoPullback_hom_fst
  have hkey : ∀ s, p.pullbackSectionsLE L'.obj ⊤ ⊤ p.preimage_top.ge s =
      ((Scheme.Modules.pullbackCongr he_p).hom.app L'.obj).app ⊤
        (((Scheme.Modules.pullbackComp hsq.isoPullback.hom
          (pullback.fst f' (Spec.map φ))).hom.app L'.obj).app ⊤
          (hsq.isoPullback.hom.pullbackSectionsLE
            ((Scheme.Modules.pullback (pullback.fst f' (Spec.map φ))).obj L'.obj) ⊤ ⊤
            hsq.isoPullback.hom.preimage_top.ge
            ((pullback.fst f' (Spec.map φ)).pullbackSectionsLE L'.obj ⊤ ⊤
              (pullback.fst f' (Spec.map φ)).preimage_top.ge s))) := by
    intro s
    calc p.pullbackSectionsLE L'.obj ⊤ ⊤ p.preimage_top.ge s
        = ((Scheme.Modules.pullbackCongr he_p).hom.app L'.obj).app ⊤
            ((hsq.isoPullback.hom ≫ pullback.fst f' (Spec.map φ)).pullbackSectionsLE L'.obj ⊤ ⊤
              (hsq.isoPullback.hom ≫ pullback.fst f' (Spec.map φ)).preimage_top.ge s) :=
          (Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ he_p s).symm
      _ = ((Scheme.Modules.pullbackCongr he_p).hom.app L'.obj).app ⊤
            (((Scheme.Modules.pullbackComp hsq.isoPullback.hom
              (pullback.fst f' (Spec.map φ))).hom.app L'.obj).app ⊤
              (hsq.isoPullback.hom.pullbackSectionsLE
                ((Scheme.Modules.pullback (pullback.fst f' (Spec.map φ))).obj L'.obj) ⊤ ⊤
                hsq.isoPullback.hom.preimage_top.ge
                ((pullback.fst f' (Spec.map φ)).pullbackSectionsLE L'.obj ⊤ ⊤
                  (pullback.fst f' (Spec.map φ)).preimage_top.ge s))) :=
          congrArg _ (Scheme.Hom.pullbackSectionsLE_comp_hom _ _ _ _ _ _ _ s).symm
  intro t
  obtain ⟨t₁, ht₁⟩ := (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackCongr he_p).hom.app L'.obj).app ⊤)).surjective t
  obtain ⟨t₂, ht₂⟩ := (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackComp hsq.isoPullback.hom
      (pullback.fst f' (Spec.map φ))).hom.app L'.obj).app ⊤)).surjective t₁
  obtain ⟨t₃, ht₃⟩ := (bijective_pullbackSectionsLE_top hsq.isoPullback.hom _ _).surjective t₂
  obtain ⟨s, hs⟩ := hsurj_p₀ t₃
  exact ⟨s, by rw [hkey s, hs, ht₃, ht₂, ht₁]⟩

end HodgeAtoms.Stack
