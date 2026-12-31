module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.monoOfDualEpi
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The pullback of the scheme tautological inclusion along any morphism into the projective
bundle of lines is a monomorphism of modules. -/
theorem schemeTautologicalIncl_pullback_mono {T T' : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf T)
    (s : T' ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules)) :
    Mono ((Scheme.Modules.pullback s).map (schemeTautologicalIncl E)) := by
  let π := @Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
    (dualQuasicoherent E).property
  obtain ⟨inclf, Qf, codIso, hincl, hQ, hdual⟩ := schemeTautologicalIncl_flf E
  have : Epi (schemeDegreeOneQuotient E) := by
    rw [schemeDegreeOneQuotient_eq_quasicoherent]
    exact schemeTautologicalQuotient_epi (dualQuasicoherent E)
  have hQeq : Qf.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
      schemeDegreeOneQuotient E := by
    have h := congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ ·) hQ
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h
    exact h
  have epi_mid : ∀ {S : Scheme.{u}} {A B C D : FiniteLocallyFreeSheaf S}
      (i : A ≅ B) (f : B ⟶ C) (j : C ≅ D) (q : A ⟶ D),
      i.hom ≫ f ≫ j.hom = q → Epi q.hom → Epi f.hom := by
    intro S A B C D i f j q h hq
    have hf : f = i.inv ≫ q ≫ j.inv := by
      have h' := congrArg (fun m => i.inv ≫ m ≫ j.inv) h
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h'
    have hfh : f.hom = i.inv.hom ≫ q.hom ≫ j.inv.hom := by
      rw [hf]
      rfl
    have hi : IsIso i.inv.hom := Functor.map_isIso (ObjectProperty.ι _) i.inv
    have hj : IsIso j.inv.hom := Functor.map_isIso (ObjectProperty.ι _) j.inv
    rw [hfh]
    exact epi_comp' (IsIso.epi_of_iso _) (epi_comp' hq (IsIso.epi_of_iso _))
  have epi_right : ∀ {S : Scheme.{u}} {A B C D : FiniteLocallyFreeSheaf S}
      (f : A ⟶ B) (i : B ≅ C) (j : A ≅ D) (g : D ⟶ C),
      f ≫ i.hom = j.hom ≫ g → Epi f.hom → Epi g.hom := by
    intro S A B C D f i j g h hf
    have hg : g = j.inv ≫ f ≫ i.hom := by
      have h' := congrArg (j.inv ≫ ·) h
      simpa only [Iso.inv_hom_id_assoc] using h'.symm
    have hgh : g.hom = j.inv.hom ≫ f.hom ≫ i.hom.hom := by
      rw [hg]
      rfl
    have hj : IsIso j.inv.hom := Functor.map_isIso (ObjectProperty.ι _) j.inv
    have hi : IsIso i.hom.hom := Functor.map_isIso (ObjectProperty.ι _) i.hom
    rw [hgh]
    exact epi_comp' (IsIso.epi_of_iso _) (epi_comp' hf (IsIso.epi_of_iso _))
  have mono_conj : ∀ {A B A' B' : T'.Modules}
      {f : A ⟶ B} {g : A' ⟶ B'} {hA : A' = A} {hB : B = B'},
      g = eqToHom hA ≫ f ≫ eqToHom hB → Mono g → Mono f := by
    intro A B A' B' f g hA hB hm hg
    subst hA hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm
    rwa [← hm]
  have hQepi : Epi Qf.hom := by
    rw [hQeq]
    exact epi_comp' (IsIso.epi_of_iso _) inferInstance
  have hdual_epi : Epi (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom :=
    epi_mid _ _ _ _ hdual hQepi
  have : (Scheme.Modules.pullback s).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction s)
  have : Epi ((Scheme.Modules.pullback s).map
      (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom) :=
    Functor.map_epi _ _
  have hpull_epi : Epi ((FiniteLocallyFreeSheaf.pullback s).map
      (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op)).hom := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    exact epi_comp' (IsIso.epi_of_iso _) (epi_comp' inferInstance (IsIso.epi_of_iso _))
  have : Epi (FiniteLocallyFreeSheaf.dualFunctor.map
      ((FiniteLocallyFreeSheaf.pullback s).map inclf).op).hom :=
    epi_right _ _ _ _ (FiniteLocallyFreeSheaf.pullbackDualIso_naturality s inclf) hpull_epi
  have hmono_pull_flf : Mono ((FiniteLocallyFreeSheaf.pullback s).map inclf).hom :=
    mono_of_dual_epi ((FiniteLocallyFreeSheaf.pullback s).map inclf)
  have hmono_pull_mod : Mono ((Scheme.Modules.pullback s).map inclf.hom) :=
    mono_conj (FiniteLocallyFreeSheaf.pullback_map_hom s inclf) hmono_pull_flf
  rw [← hincl, Functor.map_comp]
  have : IsIso ((Scheme.Modules.pullback s).map
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E))) :=
    Functor.map_isIso _ _
  exact mono_comp' hmono_pull_mod (IsIso.mono_of_iso _)

end HodgeAtoms.Stack
